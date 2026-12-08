import AggarwalHuang.GaussianGraphTwoPoleBounds

/-! # Two exterior poles have a uniform actual Gaussian graph bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section

theorem VerticalGraph.gaussian_twoPole_exterior_integrable_integral_norm_le (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (z₁ z₂ : ℂ) (hExt₁ : B+1 ≤ |z₁.re|) (hExt₂ : B+1 ≤ |z₂.re|) :
    let K := fun y => G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/((G.path y-z₁)*(G.path y-z₂)))
    Integrable K ∧ (∫ y,‖K y‖) ≤ ∫ y,‖G.velocity y*gaussianInverseHeatIntegrand p t E (G.path y)‖ := by
  intro K
  have hDen {z : ℂ} (hExt : B+1 ≤ |z.re|) (y : ℝ) : 1 ≤ ‖G.path y-z‖ := by
    have hTri := abs_sub_abs_le_abs_sub z.re (G.path y).re
    have hAbs : 1 ≤ |(G.path y).re-z.re| := by rw [abs_sub_comm];linarith only [hExt,hB y,hTri]
    exact hAbs.trans (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (G.path y-z))
  have hOff {z : ℂ} (hExt : B+1 ≤ |z.re|) : (G.path z.im).re ≠ z.re := by
    intro he
    have h := hB z.im
    rw [he] at h
    linarith only [h,hExt]
  have hI : Integrable K := by
    by_cases hEq : z₁=z₂
    · subst z₂
      simpa only [K,pow_two] using G.integrable_gaussian_div_pole hB hVel hM p ht E z₁ (hOff hExt₁) 2
    · exact G.integrable_gaussian_twoPole hB hVel hM p ht E z₁ z₂ (hOff hExt₁) (hOff hExt₂) hEq
  have hN := G.integrable_gaussian_numerator hB hVel hM p ht E
  refine ⟨hI,integral_mono hI.norm hN.norm (fun y => ?_)⟩
  have hProduct : 1 ≤ ‖G.path y-z₁‖*‖G.path y-z₂‖ :=
    one_le_mul_of_one_le_of_one_le (hDen hExt₁ y) (hDen hExt₂ y)
  dsimp only [K]
  rw [norm_mul,norm_div,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hProduct) (norm_nonneg _)

end
end AggarwalHuang
