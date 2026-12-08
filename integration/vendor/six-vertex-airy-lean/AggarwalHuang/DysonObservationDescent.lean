import AggarwalHuang.DysonBoundaryObservationGaussian

/-!
# Gaussian descent along the vertical observation ray

The inverse characteristic maps the vertical ray above an observation
point to a genuine descent curve.  Its real phase decreases by at
least the square of the observation height divided by four times the
Dyson time.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem hasDerivAt_stieltjesSubordination_vertical
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (E : ℝ) :
    HasDerivAt (fun q : ℝ => stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint E q))
      (Complex.I*(1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
        (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint E η)))⁻¹) η := by
  have hZ : HasDerivAt (fun q : ℝ => stieltjesSpectralPoint E q) Complex.I η := by
    unfold stieltjesSpectralPoint
    simpa only [Complex.ofReal_one,one_mul,id_eq] using
      ((hasDerivAt_id η).ofReal_comp.mul_const Complex.I).const_add (E:ℂ)
  have h := (hasDerivAt_stieltjesSubordination μ hμ hτ
    (z := stieltjesSpectralPoint E η) (by simpa using hη)).scomp η hZ
  simpa only [Function.comp_def,smul_eq_mul] using h

theorem hasDerivAt_re_finiteDysonPhase_verticalObservation
    {m : ℕ} (x : Fin (m+1) → ℝ) {t η : ℝ} (ht : 0 < t)
    (hη : 0 < η) (E : ℝ) :
    let W (q : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (stieltjesSpectralPoint E q)
    let d := (1-(t*criticalCount m:ℝ)*stieltjesInverseSquareIntegral
      (dysonEmpiricalLaw x : Measure ℝ) (W η))⁻¹
    HasDerivAt (fun q : ℝ => (finiteDysonPhase t E x (W q)).re) (-η/t*d.re) η := by
  intro W d
  have hW : HasDerivAt W (Complex.I*d) η :=
    hasDerivAt_stieltjesSubordination_vertical (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) hη E
  have hPos : 0 < (W η).im := stieltjesSubordination_im_pos
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (by simpa using hη)
  have hSlit (i : Fin (m+1)) : W η-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hPos.ne'))
  have hPhase := (hasDerivAt_finiteDysonPhase x ht E (W η) hSlit).scomp η hW
  have hChar := finiteDysonPhaseDeriv_at_subordination x ht E
    (z := stieltjesSpectralPoint E η) (by simpa using hη.le)
  change (W η-(E:ℂ))/(t:ℂ)+∑ i, (W η-(x i:ℂ))⁻¹ = _ at hChar
  rw [hChar] at hPhase
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt η hPhase
  convert hRe using 1
  · rfl
  change -η/t*d.re = ((Complex.I*d)*((stieltjesSpectralPoint E η-(E:ℂ))/(t:ℂ))).re
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero,stieltjesSpectralPoint_re,
    stieltjesSpectralPoint_im]
  ring

theorem re_finiteDysonPhase_verticalObservation_quadratic_le
    {m : ℕ} (x : Fin (m+1) → ℝ) {t η : ℝ} (ht : 0 < t)
    (hη : 0 ≤ η) (E : ℝ) :
    let W (q : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (stieltjesSpectralPoint E q)
    (finiteDysonPhase t E x (W η)).re+η^2/(4*t) ≤ (finiteDysonPhase t E x (W 0)).re := by
  intro W
  let d (q : ℝ) := (1-(t*criticalCount m:ℝ)*stieltjesInverseSquareIntegral
    (dysonEmpiricalLaw x : Measure ℝ) (W q))⁻¹
  let G (q : ℝ) := (finiteDysonPhase t E x (W q)).re+q^2/(4*t)
  have hD (q : ℝ) (hq : 0 < q) : HasDerivAt G (q/t*(1/2-(d q).re)) q := by
    have hPhase := hasDerivAt_re_finiteDysonPhase_verticalObservation x ht hq E
    have hSquare : HasDerivAt (fun q : ℝ => q^2/(4*t)) (q/(2*t)) q := by
      convert ((hasDerivAt_id q).pow 2).div_const (4*t) using 1
      · rfl
      · simp only [id_eq]
        ring
    convert hPhase.add hSquare using 1
    dsimp only [d]
    ring
  have hCont : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hW : ContinuousAt W q := by
      apply (continuous_stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))).continuousAt.comp
      change ContinuousAt (fun r : ℝ => (E:ℂ)+(r:ℂ)*Complex.I) q
      fun_prop
    have hP : ContinuousAt (fun z : ℂ => (finiteDysonPhase t E x z).re) (W q) :=
      continuousAt_re_finiteDysonPhase x t E
        (fun i => stieltjesSubordination_dyson_ne_node x ht (stieltjesSpectralPoint E q) i)
    exact (hP.comp (x:=q) hW).add (by fun_prop)
  have hAnti : AntitoneOn G (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hCont.continuousOn
      (f' := fun q => q/t*(1/2-(d q).re))
    · rw [interior_Ici]
      exact fun q hq => (hD q hq).hasDerivWithinAt
    · rw [interior_Ici]
      intro q hq
      have hSlope := half_le_re_stieltjesSubordination_derivative
        (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
        (mul_pos ht (criticalCount_pos m)) hq E
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hq.le ht.le) (sub_nonpos.mpr hSlope)
  have h := hAnti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hη) hη
  simpa only [G,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] using h

theorem norm_exp_finiteDysonPhase_verticalBoundaryObservation_sub_le_gaussian
    {m : ℕ} (x : Fin (m+1) → ℝ) {t η : ℝ} (ht : 0 < t)
    (hη : 0 ≤ η) (E y : ℝ) :
    let W (z : ℂ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) z
    ‖Complex.exp (finiteDysonPhase t E x (W (stieltjesSpectralPoint E η))-
      finiteDysonPhase t E x (W (y:ℂ)))‖ ≤ Real.exp (-(η^2+(y-E)^2)/(4*t)) := by
  intro W
  have hDescent := re_finiteDysonPhase_verticalObservation_quadratic_le x ht hη E
  have hAscent := re_finiteDysonPhase_boundary_subordination_quadratic_ge x ht E y
  simp only [stieltjesSpectralPoint,Complex.ofReal_zero,zero_mul,add_zero] at hDescent
  rw [Complex.norm_exp,Complex.sub_re]
  apply Real.exp_le_exp.mpr
  dsimp only [W,stieltjesSpectralPoint] at *
  calc
    _ ≤ -η^2/(4*t)-(y-E)^2/(4*t) := by linear_combination hDescent+hAscent
    _ = _ := by ring

end
end AggarwalHuang
