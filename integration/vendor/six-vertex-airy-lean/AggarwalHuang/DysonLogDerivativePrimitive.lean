import AggarwalHuang.DysonAffineVerticalArc
import AggarwalHuang.DysonMorseComplementCountCancellation

/-!
# Exact phase primitives on the actual upper core and right vertical cap
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem DysonContourArc.integral_dyson_logDerivative_eq_phase_sub {a b : ℝ}
    (hab : a ≤ b) (δ : DysonContourArc a b) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hSlit : ∀ r ∈ Icc a b,∀ i,δ.path r-(x i:ℂ) ∈ Complex.slitPlane) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    δ.integral (fun z => (F z)⁻¹*deriv F z)=
      finiteDysonPhase t E x (δ.path b)-finiteDysonPhase t E x (δ.path a) := by
  intro F
  have hNZ (z : ℂ) (hz : z ∈ δ.path '' Icc a b) : F z ≠ 0 := by
    rcases hz with ⟨r,hr,rfl⟩
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    exact Complex.slitPlane_ne_zero (hSlit r hr i) (sub_eq_zero.mpr he)
  apply δ.integral_eq_sub_of_primitive hab
  · rintro z ⟨r,hr,rfl⟩
    rw [deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht E (δ.path r) (hSlit r hr)]
    exact hasDerivAt_finiteDysonPhase x ht E (δ.path r) (hSlit r hr)
  · exact (((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E).continuous.continuousOn).inv₀ hNZ).mul
      (continuous_gaussianInverseHeatIntegrand_deriv (dysonStartingPolynomial x) t E).continuousOn

theorem integral_c1_upper_core_dyson_logDerivative (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (hUpper : ∀ r,0 < (S r).im)
    {a b : ℝ} (hab : a ≤ b) {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (c1DysonContourArc S hDiff hDeriv a b).integral (fun z => (F z)⁻¹*deriv F z)=
      finiteDysonPhase t E x (S b)-finiteDysonPhase t E x (S a) := by
  apply DysonContourArc.integral_dyson_logDerivative_eq_phase_sub hab (c1DysonContourArc S hDiff hDeriv a b) x ht E
  intro r _ i
  apply Complex.mem_slitPlane_iff.mpr
  right
  simpa only [c1DysonContourArc,Complex.sub_im,Complex.ofReal_im,sub_zero] using (hUpper r).ne'

theorem integral_vertical_right_cap_dyson_logDerivative {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U : ℝ) (hRight : ∀ i,x i < U) {h : ℝ} (hh : 0 ≤ h) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ((VerticalGraph.vertical U).arc 0 h).integral (fun z => (F z)⁻¹*deriv F z)=
      finiteDysonPhase t E x (verticalLinePoint U h)-finiteDysonPhase t E x (U:ℂ) := by
  have h := DysonContourArc.integral_dyson_logDerivative_eq_phase_sub hh
    ((VerticalGraph.vertical U).arc 0 h) x ht E (fun r _ i =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (by
        simpa only [VerticalGraph.arc,VerticalGraph.vertical,Complex.sub_re,verticalLinePoint_re,
          Complex.ofReal_re] using sub_pos.mpr (hRight i))))
  simpa only [VerticalGraph.arc,VerticalGraph.vertical,verticalLinePoint,Complex.ofReal_zero,zero_mul,add_zero] using h

theorem im_finiteDysonPhase_real_right_zero {n : ℕ} (x : Fin n → ℝ)
    (t E U : ℝ) (hRight : ∀ i,x i < U) : (finiteDysonPhase t E x (U:ℂ)).im=0 := by
  have hSum : (∑ i,Complex.log ((U:ℂ)-(x i:ℂ))).im=0 := by
    change Complex.imCLM (∑ i,Complex.log ((U:ℂ)-(x i:ℂ)))=0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Complex.imCLM_apply,Complex.log_im,←Complex.ofReal_sub]
    exact Complex.arg_ofReal_of_nonneg (sub_pos.mpr (hRight i)).le
  unfold finiteDysonPhase
  rw [Complex.add_im,hSum]
  simp only [←Complex.ofReal_sub,←Complex.ofReal_pow,Complex.div_ofReal_im,Complex.ofReal_im,
    zero_div,add_zero]

end

end AggarwalHuang
