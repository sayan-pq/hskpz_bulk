import AggarwalHuang.DysonTransverseCoordinates

/-!
# Shifted Gaussian poles in the actual transverse saddle coordinates
-/

namespace AggarwalHuang

open Complex MeasureTheory

noncomputable section

def dysonTransverseGaussianPole (a : ℝ) (c : ℂ) (p : ℝ×ℝ) : ℝ :=
  Real.exp (-a*(p.1^2+p.2^2))/‖dysonTransverseCoordinate p-c‖

/-- The determinant-one transverse coordinate change preserves absolute
integrability and gives uniform and inverse-separation Gaussian bounds. -/
theorem integrable_dysonTransverseGaussianPole_and_integral_bounds {a : ℝ}
    (ha : 0<a) (c : ℂ) :
    Integrable (dysonTransverseGaussianPole a c) ((volume : Measure ℝ).prod volume) ∧
      (∫ p : ℝ×ℝ, dysonTransverseGaussianPole a c p ∂((volume : Measure ℝ).prod volume))≤
        3*Real.pi/Real.sqrt (a/2) ∧
      (c≠0 → (∫ p : ℝ×ℝ, dysonTransverseGaussianPole a c p ∂((volume : Measure ℝ).prod volume))≤
        28*Real.pi/(a*‖c‖)) := by
  have hHalf : 0<a/2 := by positivity
  obtain ⟨hBI,hB⟩ := integrable_gaussianShiftedComplexPole_and_integral_le hHalf c
  let B (p : ℝ×ℝ) := gaussianShiftedComplexPole (a/2) c (dysonTransverseCoordinate p)
  have hBC : Integrable B ((volume : Measure ℝ).prod volume) :=
    measurePreserving_dysonTransverseCoordinate.integrable_comp_of_integrable hBI
  have hPoint (p : ℝ×ℝ) : ‖dysonTransverseGaussianPole a c p‖≤B p := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold dysonTransverseGaussianPole; positivity)]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (dysonTransverseCoordinate_norm_sq_le p) ha.le
    nlinarith only [h]
  have hFI : Integrable (dysonTransverseGaussianPole a c) ((volume : Measure ℝ).prod volume) :=
    hBC.mono' (by apply Measurable.aestronglyMeasurable; unfold dysonTransverseGaussianPole dysonTransverseCoordinate; fun_prop)
      (ae_of_all _ hPoint)
  have hI : (∫ p : ℝ×ℝ, dysonTransverseGaussianPole a c p ∂((volume : Measure ℝ).prod volume))≤
      ∫ z : ℂ, gaussianShiftedComplexPole (a/2) c z := by
    refine (integral_mono_ae hFI hBC (ae_of_all _ fun p => (le_abs_self _).trans (hPoint p))).trans_eq ?_
    exact measurePreserving_dysonTransverseCoordinate.integral_comp
      measurableEmbedding_dysonTransverseCoordinate (gaussianShiftedComplexPole (a/2) c)
  refine ⟨hFI,hI.trans hB,fun hc => (hI.trans (integral_gaussianShiftedComplexPole_le_separated hHalf hc)).trans_eq ?_⟩
  have hD : 0<‖c‖ := norm_pos_iff.mpr hc
  field_simp [ha.ne',hD.ne']
  ring

/-- A complex two-saddle integrand with the transverse Gaussian
majorant has the same uniform and inverse-separation estimates. -/
theorem norm_integral_le_dysonTransverseGaussianPole {a C : ℝ}
    (ha : 0<a) (hC : 0≤C) (c : ℂ) (f : ℝ×ℝ → ℂ)
    (hf : AEStronglyMeasurable f ((volume : Measure ℝ).prod volume))
    (hBound : ∀ᵐ p ∂((volume : Measure ℝ).prod volume), ‖f p‖≤C*dysonTransverseGaussianPole a c p) :
    Integrable f ((volume : Measure ℝ).prod volume) ∧
      ‖∫ p : ℝ×ℝ, f p ∂((volume : Measure ℝ).prod volume)‖≤C*(3*Real.pi/Real.sqrt (a/2)) ∧
      (c≠0 → ‖∫ p : ℝ×ℝ, f p ∂((volume : Measure ℝ).prod volume)‖≤C*(28*Real.pi/(a*‖c‖))) := by
  obtain ⟨hMI,hMU,hMS⟩ := integrable_dysonTransverseGaussianPole_and_integral_bounds ha c
  have hBI := hMI.const_mul C
  have hFI : Integrable f ((volume : Measure ℝ).prod volume) := hBI.mono' hf hBound
  have hI := norm_integral_le_of_norm_le hBI hBound
  rw [integral_const_mul] at hI
  exact ⟨hFI,hI.trans (mul_le_mul_of_nonneg_left hMU hC),
    fun hc => hI.trans (mul_le_mul_of_nonneg_left (hMS hc) hC)⟩

end
end AggarwalHuang
