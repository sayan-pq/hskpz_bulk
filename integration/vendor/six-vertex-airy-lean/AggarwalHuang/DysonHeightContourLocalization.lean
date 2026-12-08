import AggarwalHuang.DysonGeneralHeightContour
import AggarwalHuang.StieltjesSubordinationModulus

/-!
# Quantitative global localization of the arbitrary-support height contour
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem re_finiteDysonPhase_subordination_quartic_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t η R S : ℝ} (ht : 0 < t) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hR : ∀ i, |x i| ≤ R) (E y : ℝ) (hE : |E| ≤ S) (hy : |y| ≤ S) :
    let τ := t*criticalCount m
    let L := |R|+S+1+τ*((τ⁻¹+1)/2)
    let W (r : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (stieltjesSpectralPoint r η)
    (finiteDysonPhase t E x (W E)).re+η/t*(W E).im+
        criticalCount m/(8*L^4)*((W y).re-(W E).re)^4 ≤
      (finiteDysonPhase t E x (W y)).re+η/t*(W y).im := by
  intro τ L W
  let μ : Measure ℝ := dysonEmpiricalLaw x
  have hμ : μ ≠ 0 := dysonEmpiricalLaw_ne_zero x
  have hτ : 0 < τ := mul_pos ht (criticalCount_pos m)
  have hS : 0 ≤ S := (abs_nonneg E).trans hE
  have hL : 0 < L := by
    have hPos : 0 < τ*((τ⁻¹+1)/2) := mul_pos hτ (by positivity)
    dsimp only [L]
    positivity
  let U (r : ℝ) := (W r).re
  let d (r : ℝ) := (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (W r))⁻¹
  let c := criticalCount m/(8*L^4)
  let G (r : ℝ) := (finiteDysonPhase t E x (W r)).re+η/t*(W r).im-c*(U r-U E)^4
  let D (r : ℝ) := ((r-E)/t-4*c*(U r-U E)^3)*(d r).re
  have hU (r : ℝ) : HasDerivAt U (d r).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_stieltjesSubordination_horizontal μ hμ hτ hη r)
  have hD (r : ℝ) : HasDerivAt G (D r) r := by
    have h := (hasDerivAt_re_finiteDysonPhase_subordination x ht hη E r).sub
      ((((hU r).sub_const (U E)).pow 4).const_mul c)
    convert h using 1
    simp only [D,Nat.cast_ofNat,Nat.reduceSub]
    ring
  have hDnonneg (r : ℝ) : 0 ≤ (d r).re :=
    re_stieltjesSubordination_derivative_nonneg μ hμ hτ hη r
  have hBound (r : ℝ) (hr : |r| ≤ S) : ∀ᵐ z : ℝ ∂μ, ‖(z:ℂ)-W r‖ ≤ L := by
    have h := norm_sub_stieltjesSubordination_horizontal_le μ hμ hτ hη.le
      (ae_bound_dysonEmpiricalLaw hR) hr
    have hMass : μ.real univ = 1 := by simp [μ]
    rw [hMass] at h
    filter_upwards [h] with z hz
    exact hz.trans (by dsimp only [L]; linarith only [hη₁])
  have hCubic (a b : ℝ) (ha : |a| ≤ S) (hb : |b| ≤ S) (hab : a ≤ b) :
      t*criticalCount m*(U b-U a)^3 ≤ 2*L^4*(b-a) := by
    have h := stieltjesSubordination_horizontal_cubic_bound μ hμ hτ hη.le hL hab
      (hBound a ha) (hBound b hb)
    have hMass : μ.real univ = 1 := by simp [μ]
    simpa only [hMass,mul_one] using h
  have hSignRight (r : ℝ) (hr : |r| ≤ S) (her : E ≤ r) : 0 ≤ D r := by
    have h := hCubic E r hE hr her
    have hC : 4*c*(U r-U E)^3 ≤ (r-E)/t := by
      change 4*(criticalCount m/(8*L^4))*(U r-U E)^3 ≤ (r-E)/t
      have he : 4*(criticalCount m/(8*L^4))*(U r-U E)^3 =
          (criticalCount m*(U r-U E)^3)/(2*L^4) := by field_simp; ring
      rw [he]
      apply (div_le_div_iff₀ (by positivity : 0 < 2*L^4) ht).mpr
      nlinarith only [h]
    exact mul_nonneg (sub_nonneg.mpr hC) (hDnonneg r)
  have hSignLeft (r : ℝ) (hr : |r| ≤ S) (her : r ≤ E) : D r ≤ 0 := by
    have h := hCubic r E hr hE her
    have hC : (r-E)/t ≤ 4*c*(U r-U E)^3 := by
      change (r-E)/t ≤ 4*(criticalCount m/(8*L^4))*(U r-U E)^3
      have he : 4*(criticalCount m/(8*L^4))*(U r-U E)^3 =
          (criticalCount m*(U r-U E)^3)/(2*L^4) := by field_simp; ring
      rw [he]
      apply (div_le_div_iff₀ ht (by positivity : 0 < 2*L^4)).mpr
      nlinarith only [h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hC) (hDnonneg r)
  have hG : G E ≤ G y := by
    rcases le_total E y with he | he
    · have hMono : MonotoneOn G (Icc E y) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun r _ => (hD r).continuousAt.continuousWithinAt) (f' := D)
        · exact fun r _ => (hD r).hasDerivWithinAt
        · rw [interior_Icc]
          intro r hr
          apply hSignRight r _ hr.1.le
          rw [abs_le] at hE hy ⊢
          exact ⟨hE.1.trans hr.1.le,hr.2.le.trans hy.2⟩
      exact hMono ⟨le_rfl,he⟩ ⟨he,le_rfl⟩ he
    · have hAnti : AntitoneOn G (Icc y E) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun r _ => (hD r).continuousAt.continuousWithinAt) (f' := D)
        · exact fun r _ => (hD r).hasDerivWithinAt
        · rw [interior_Icc]
          intro r hr
          apply hSignLeft r _ hr.2.le
          rw [abs_le] at hE hy ⊢
          exact ⟨hy.1.trans hr.1.le,hr.2.le.trans hE.2⟩
      exact hAnti ⟨le_rfl,he⟩ ⟨he,le_rfl⟩ he
  dsimp only [G] at hG
  rw [sub_self,zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero,sub_zero] at hG
  change _+c*(U y-U E)^4 ≤ _
  linarith only [hG]

/-- A quartic global phase lower bound remains valid through every zero-height
transition of the actual semicircle-convolution contour. -/
theorem re_finiteDysonPhase_boundary_subordination_quartic_le
    {m : ℕ} (x : Fin (m+1) → ℝ) {t R S : ℝ} (ht : 0 < t)
    (hR : ∀ i, |x i| ≤ R) (E y : ℝ) (hE : |E| ≤ S) (hy : |y| ≤ S) :
    let τ := t*criticalCount m
    let L := |R|+S+1+τ*((τ⁻¹+1)/2)
    let W (r : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (r:ℂ)
    (finiteDysonPhase t E x (W E)).re+criticalCount m/(8*L^4)*((W y).re-(W E).re)^4 ≤
      (finiteDysonPhase t E x (W y)).re := by
  intro τ L W
  let η (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  let V (r q : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (stieltjesSpectralPoint r q)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hV (r : ℝ) : Tendsto (fun j => V r (η j)) atTop (𝓝 (W r)) := by
    have hZ : Tendsto (fun j => stieltjesSpectralPoint r (η j)) atTop (𝓝 (r:ℂ)) := by
      simpa only [stieltjesSpectralPoint,Complex.ofReal_zero,zero_mul,add_zero] using
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hη |>.mul_const Complex.I)
    exact (continuous_stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))).continuousAt.tendsto.comp hZ
  have hG (r : ℝ) : Tendsto (fun j => (finiteDysonPhase t E x (V r (η j))).re+η j/t*(V r (η j)).im)
      atTop (𝓝 (finiteDysonPhase t E x (W r)).re) := by
    have hF := (continuousAt_re_finiteDysonPhase x t E
      (fun i => stieltjesSubordination_dyson_ne_node x ht (r:ℂ) i)).tendsto.comp (hV r)
    have hIm := Complex.continuous_im.continuousAt.tendsto.comp (hV r)
    simpa only [zero_div,zero_mul,add_zero] using hF.add ((hη.div_const t).mul hIm)
  have hRe (r : ℝ) : Tendsto (fun j => (V r (η j)).re) atTop (𝓝 (W r).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hV r)
  have hQ := ((hRe y).sub (hRe E)).pow 4 |>.const_mul (criticalCount m/(8*L^4))
  apply le_of_tendsto_of_tendsto ((hG E).add hQ) (hG y)
  apply Eventually.of_forall
  intro j
  exact re_finiteDysonPhase_subordination_quartic_le x ht
    (one_div_pos.mpr (by positivity : 0 < (j:ℝ)+1))
    ((div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by linarith only [show 0 ≤ (j:ℝ) from Nat.cast_nonneg j])) hR E y hE hy

theorem re_finiteDysonPhase_on_heightGraph_quartic_le
    {m : ℕ} (x : Fin (m+1) → ℝ) {t R S u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hR : ∀ i, |x i| ≤ R) (hMass : dysonHeightMass x u v = t⁻¹)
    (s : ℝ) (hE : |dysonGraphEdge t x u v| ≤ S)
    (hy : |stieltjesBoundaryCoordinate (dysonEmpiricalLaw x : Measure ℝ) (t*criticalCount m) s| ≤ S) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let τ := t*criticalCount m
    let L := |R|+S+1+τ*((τ⁻¹+1)/2)
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re+
        criticalCount m/(8*L^4)*(s-u)^4 ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesBoundaryPoint μ τ s)).re := by
  intro μ τ L
  have h := re_finiteDysonPhase_boundary_subordination_quartic_le x ht hR
    (dysonGraphEdge t x u v) (stieltjesBoundaryCoordinate μ τ s) hE hy
  dsimp only at h
  rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass,
    stieltjesSubordination_boundaryCoordinate_eq μ (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)),stieltjesSpectralPoint_re] at h
  simpa only [stieltjesBoundaryPoint,stieltjesSpectralPoint_re] using h

end
end AggarwalHuang
