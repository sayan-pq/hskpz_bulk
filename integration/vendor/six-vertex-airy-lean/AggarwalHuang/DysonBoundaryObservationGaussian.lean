import AggarwalHuang.StieltjesSubordinationHalfSlope
import AggarwalHuang.DysonGeneralHeightContour
import AggarwalHuang.DysonGlobalVerticalDescent

/-!
# Uniform Gaussian ascent in the actual observation coordinate

The horizontal subordination derivative has real part at least one
half.  The real phase consequently grows quadratically in the
observation coordinate, with no support or conditioning constant.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem re_finiteDysonPhase_subordination_quadratic_ge {m : ℕ} (x : Fin (m+1) → ℝ)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (E y : ℝ) :
    let W (r : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (stieltjesSpectralPoint r η)
    (finiteDysonPhase t E x (W E)).re+η/t*(W E).im+(y-E)^2/(4*t) ≤
      (finiteDysonPhase t E x (W y)).re+η/t*(W y).im := by
  intro W
  let d (r : ℝ) := (1-(t*criticalCount m:ℝ)*stieltjesInverseSquareIntegral
    (dysonEmpiricalLaw x : Measure ℝ) (W r))⁻¹
  let G (r : ℝ) := (finiteDysonPhase t E x (W r)).re+η/t*(W r).im-(r-E)^2/(4*t)
  have hSlope (r : ℝ) : (1/2:ℝ) ≤ (d r).re :=
    half_le_re_stieltjesSubordination_derivative (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) hη r
  have hD (r : ℝ) : HasDerivAt G ((r-E)/t*((d r).re-1/2)) r := by
    have hPhase := hasDerivAt_re_finiteDysonPhase_subordination x ht hη E r
    change HasDerivAt (fun q => (finiteDysonPhase t E x (W q)).re+η/t*(W q).im)
      ((r-E)/t*(d r).re) r at hPhase
    have hSquare : HasDerivAt (fun q : ℝ => (q-E)^2/(4*t)) ((r-E)/(2*t)) r := by
      convert (((hasDerivAt_id r).sub_const E).pow 2).div_const (4*t) using 1
      · rfl
      · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
        ring
    convert hPhase.sub hSquare using 1 <;> first | rfl | ring
  have hCont : Continuous G := continuous_iff_continuousAt.mpr fun r => (hD r).continuousAt
  have hLeft : AntitoneOn G (Iic E) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _) hCont.continuousOn
      (f' := fun r => (r-E)/t*((d r).re-1/2))
    · exact fun r _ => (hD r).hasDerivWithinAt
    · rw [interior_Iic]
      intro r hr
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hr.le) ht.le) (sub_nonneg.mpr (hSlope r))
  have hRight : MonotoneOn G (Ici E) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hCont.continuousOn
      (f' := fun r => (r-E)/t*((d r).re-1/2))
    · exact fun r _ => (hD r).hasDerivWithinAt
    · rw [interior_Ici]
      intro r hr
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hr.le) ht.le) (sub_nonneg.mpr (hSlope r))
  have hMin : G E ≤ G y := by
    rcases le_total y E with hy | hy
    · exact hLeft (mem_Iic.mpr hy) (mem_Iic.mpr le_rfl) hy
    · exact hRight (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  dsimp only [G] at hMin
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero] at hMin
  exact le_sub_iff_add_le.mp hMin

theorem re_finiteDysonPhase_boundary_subordination_quadratic_ge {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (E y : ℝ) :
    let W (r : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (r:ℂ)
    (finiteDysonPhase t E x (W E)).re+(y-E)^2/(4*t) ≤ (finiteDysonPhase t E x (W y)).re := by
  intro W
  let η (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  let V (r q : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (stieltjesSpectralPoint r q)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hV (r : ℝ) : Tendsto (fun j => V r (η j)) atTop (𝓝 (W r)) := by
    have hZ : Tendsto (fun j => stieltjesSpectralPoint r (η j)) atTop (𝓝 (r:ℂ)) := by
      simpa only [stieltjesSpectralPoint, Complex.ofReal_zero, zero_mul, add_zero, Function.comp_def] using
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hη |>.mul_const Complex.I)
    exact (continuous_stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))).continuousAt.tendsto.comp hZ
  have hG (r : ℝ) : Tendsto (fun j => (finiteDysonPhase t E x (V r (η j))).re+η j/t*(V r (η j)).im)
      atTop (𝓝 (finiteDysonPhase t E x (W r)).re) := by
    have hF := (continuousAt_re_finiteDysonPhase x t E
      (fun i => stieltjesSubordination_dyson_ne_node x ht (r:ℂ) i)).tendsto.comp (hV r)
    have hIm := Complex.continuous_im.continuousAt.tendsto.comp (hV r)
    simpa only [zero_div, zero_mul, add_zero, Function.comp_def] using hF.add ((hη.div_const t).mul hIm)
  apply le_of_tendsto_of_tendsto ((hG E).add_const ((y-E)^2/(4*t))) (hG y)
  apply Eventually.of_forall
  intro j
  exact re_finiteDysonPhase_subordination_quadratic_ge x ht (by dsimp only [η]; positivity) E y

theorem norm_exp_finiteDysonPhase_boundaryObservation_sub_le_gaussian
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hq : 0 < q) (y : ℝ) :
    let E := dysonGraphEdge t x u v
    let Z := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (y:ℂ)
    ‖Complex.exp (finiteDysonPhase t E x (stieltjesSpectralPoint u q)-finiteDysonPhase t E x Z)‖ ≤
      Real.exp (-(v^2*dysonHeightMassSq x u v/64)*(q-v)^2-(y-E)^2/(4*t)) := by
  intro E Z
  have hAscent := re_finiteDysonPhase_boundary_subordination_quadratic_ge x ht E y
  dsimp only at hAscent
  rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass] at hAscent
  have hVertical := re_finiteDysonPhase_vertical_gaussian_le x (E:=E) ht hv hMass hq
  rw [Complex.norm_exp,Complex.sub_re]
  apply Real.exp_le_exp.mpr
  simp only [stieltjesSpectralPoint,mul_comm (q:ℂ) Complex.I,mul_comm (v:ℂ) Complex.I] at hAscent ⊢
  linarith only [hAscent,hVertical]

end
end AggarwalHuang
