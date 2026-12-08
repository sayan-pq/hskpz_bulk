import AggarwalHuang.GaussianGraphCauchyBounds

/-! # The true Gaussian two-pole graph integral stays bounded on exterior-by-compact sets -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section

theorem VerticalGraph.gaussian_twoPole_integral_eq_simplePole_difference (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (z₁ z₂ : ℂ) (hOff₁ : (G.path z₁.im).re ≠ z₁.re) (hOff₂ : (G.path z₂.im).re ≠ z₂.re) (h₁₂ : z₁ ≠ z₂) :
    (∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/((G.path y-z₁)*(G.path y-z₂))))=
      ((∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₁)))-
        (∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₂))))/(z₁-z₂) := by
  have hI₁ : Integrable (fun y => G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₁))) := by
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hVel hM p ht E z₁ hOff₁ 1
  have hI₂ : Integrable (fun y => G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₂))) := by
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hVel hM p ht E z₂ hOff₂ 1
  rw [←integral_sub hI₁ hI₂,←integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/((G.path y-z₁)*(G.path y-z₂)))=
      (G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₁))-
        G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₂)))/(z₁-z₂)
    rw [gaussian_twoPole_partial_fraction (G.path_ne hOff₁ y) (G.path_ne hOff₂ y) h₁₂]
    ring

theorem VerticalGraph.exists_gaussian_twoPole_exterior_compact_bound (G : VerticalGraph) {B M R : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ z₁ z₂ : ℂ,max (B+1) (R+1) ≤ |z₁.re| → ‖z₂‖ ≤ R →
      (G.path z₂.im).re ≠ z₂.re →
      ‖∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/((G.path y-z₁)*(G.path y-z₂)))‖ ≤ C := by
  obtain ⟨C,hC,hCompact⟩ := G.exists_gaussian_simplePole_compact_bound (R := R) hB hVel hM p ht E
  let L := ∫ y,‖G.velocity y*gaussianInverseHeatIntegrand p t E (G.path y)‖
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨L+C,add_nonneg hL hC,?_⟩
  intro z₁ z₂ hExt hZ₂ hOff₂
  have hExtG : B+1 ≤ |z₁.re| := (le_max_left _ _).trans hExt
  have hExtR : R+1 ≤ |z₁.re| := (le_max_right _ _).trans hExt
  have hOff₁ : (G.path z₁.im).re ≠ z₁.re := by
    intro he
    have h := hB z₁.im
    rw [he] at h
    linarith only [h,hExtG]
  have hDen : 1 ≤ ‖z₁-z₂‖ := by
    have hZ : |z₂.re| ≤ R := (Complex.abs_re_le_norm _).trans hZ₂
    have hTri := abs_sub_abs_le_abs_sub z₁.re z₂.re
    have hAbs : 1 ≤ |z₁.re-z₂.re| := by linarith only [hExtR,hZ,hTri]
    exact hAbs.trans (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z₁-z₂))
  have h₁₂ : z₁ ≠ z₂ := by
    intro he
    rw [he,sub_self,norm_zero] at hDen
    norm_num at hDen
  have hFirst : ‖∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₁))‖ ≤ L := by
    simpa only [div_one] using G.norm_gaussian_simplePole_integral_le_exterior hB hVel hM p ht E
      (by norm_num : (0:ℝ)<1) hExtG
  have hSecond := hCompact z₂ hZ₂ hOff₂
  rw [G.gaussian_twoPole_integral_eq_simplePole_difference hB hVel hM p ht E z₁ z₂ hOff₁ hOff₂ h₁₂,norm_div]
  calc
    _ ≤ (‖∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₁))‖+
        ‖∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₂))‖)/‖z₁-z₂‖ :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₁))‖+
        ‖∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₂))‖ :=
      div_le_self (add_nonneg (norm_nonneg _) (norm_nonneg _)) hDen
    _ ≤ L+C := add_le_add hFirst hSecond

end
end AggarwalHuang
