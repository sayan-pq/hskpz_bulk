import AggarwalHuang.DysonFullResidueReflectedCore

/-! # Exact conjugation and far-arm cases of the normalized residue product -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem verticalGraphCutOffset_conj (G : VerticalGraph)
    (hEven : ∀ y,(G.path (-y)).re=(G.path y).re) (c : ℝ) (z : ℂ) :
    verticalGraphCutOffset G c (conj z)=conj (verticalGraphCutOffset G c z) := by
  unfold verticalGraphCutOffset verticalGraphCutValue
  simp only [Complex.conj_im,Complex.conj_re,hEven,map_sub]
  split_ifs <;> simp

theorem dysonNormalizedFullResidueKernel_conj {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (t a b cR cL : ℝ) (z₁ z₂ : ℂ) :
    dysonNormalizedFullResidueKernel x GA GB t a b cR cL (conj z₁) (conj z₂)=
      conj (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z₁ z₂) := by
  unfold dysonNormalizedFullResidueKernel
  rw [gaussianInverseHeatIntegrand_dyson_conj,gaussianInverseHeatIntegrand_dyson_conj,
    gaussianInverseHeatIntegrand_dyson_conj,gaussianInverseHeatIntegrand_dyson_conj,
    verticalGraphCutOffset_conj GA hEvenA,verticalGraphCutOffset_conj GA hEvenA,
    verticalGraphCutOffset_conj GB hEvenB,verticalGraphCutOffset_conj GB hEvenB]
  simp only [map_div₀,map_mul,map_sub,map_pow]

theorem dysonNormalizedFullResidueKernel_eq_arm_cases {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂]
    (hA₁ : (GA.path z₁.im).re < z₁.re ↔ P₁) (hA₂ : (GA.path z₂.im).re < z₂.re ↔ P₂)
    (hB₁ : (GB.path z₁.im).re < z₁.re ↔ P₁) (hB₂ : (GB.path z₂.im).re < z₂.re ↔ P₂) :
    dysonNormalizedFullResidueKernel x GA GB t a b cR cL z₁ z₂=
      if P₁ then (if P₂ then 0 else Complex.exp ((((b-a)/t:ℝ):ℂ)*(z₁-z₂))/(z₁-z₂)^2)
      else (if P₂ then 1/(z₁-z₂)^2 else 0) := by
  classical
  have hFa₂ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
  have hFb₁ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
  have hRatio := dyson_gaussian_cross_observation_ratio x ht a b z₁ z₂ hz₁ hz₂
  unfold dysonNormalizedFullResidueKernel verticalGraphCutOffset verticalGraphCutValue
  simp only [hA₁,hA₂,hB₁,hB₂,if_neg hR₁.asymm,if_neg hR₂.asymm,if_pos hL₁,if_pos hL₂]
  by_cases h₁ : P₁ <;> by_cases h₂ : P₂
  all_goals simp only [h₁,h₂,if_true,if_false,zero_mul,mul_zero,sub_zero,zero_sub,zero_div,sub_self]
  · rw [←hRatio]
    congr 1
    field_simp [hFa₂,hFb₁]
  · simp

end
end AggarwalHuang
