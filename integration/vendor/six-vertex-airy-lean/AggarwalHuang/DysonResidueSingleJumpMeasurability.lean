import AggarwalHuang.DysonNormalizedResidueExpansion

/-! # Actual single-jump kernels and their supports are measurable -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem measurable_dysonNormalizedResidueSingleJumpA {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b : ℝ) :
    Measurable (fun z : ℂ × ℂ => dysonNormalizedResidueSingleJumpA x GA GB t a b z.1 z.2) := by
  have hD := measurable_gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t a
  have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hA := measurable_verticalGraphCutValue GA
  have hB := measurable_verticalGraphCutValue GB
  exact ((((hD.div (hFa.comp measurable_snd)).mul ((hFb.comp measurable_snd).div (hFb.comp measurable_fst))).mul
    (hA.comp measurable_fst)).mul ((hB.comp measurable_fst).sub (hB.comp measurable_snd))).div
      (measurable_fst.sub measurable_snd)

theorem measurable_dysonNormalizedResidueSingleJumpB {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t b : ℝ) :
    Measurable (fun z : ℂ × ℂ => dysonNormalizedResidueSingleJumpB x GA GB t b z.1 z.2) := by
  have hD := measurable_gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b
  have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hA := measurable_verticalGraphCutValue GA
  have hB := measurable_verticalGraphCutValue GB
  exact (((hD.div (hFb.comp measurable_fst)).mul ((hA.comp measurable_fst).sub (hA.comp measurable_snd))).mul
    ((hB.comp measurable_fst).sub measurable_const)).div (measurable_fst.sub measurable_snd)

theorem dysonNormalizedResidueSingleJumpA_eq_zero_of_cut_agreement {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b : ℝ) (z₁ z₂ : ℂ)
    (hAgree : ((GB.path z₁.im).re < z₁.re)=((GB.path z₂.im).re < z₂.re)) :
    dysonNormalizedResidueSingleJumpA x GA GB t a b z₁ z₂=0 := by
  have hZero : verticalGraphCutValue GB z₁-verticalGraphCutValue GB z₂=0 := by
    by_contra h
    exact (verticalGraphCutValue_sub_ne_zero_iff GB z₁ z₂).mp h hAgree
  simp only [dysonNormalizedResidueSingleJumpA,hZero,mul_zero,zero_div]

theorem dysonNormalizedResidueSingleJumpB_eq_zero_of_cut_agreement {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t b : ℝ) (z₁ z₂ : ℂ)
    (hAgree : ((GA.path z₁.im).re < z₁.re)=((GA.path z₂.im).re < z₂.re)) :
    dysonNormalizedResidueSingleJumpB x GA GB t b z₁ z₂=0 := by
  have hZero : verticalGraphCutValue GA z₁-verticalGraphCutValue GA z₂=0 := by
    by_contra h
    exact (verticalGraphCutValue_sub_ne_zero_iff GA z₁ z₂).mp h hAgree
  simp only [dysonNormalizedResidueSingleJumpB,hZero,mul_zero,zero_mul,zero_div]

def singleCutRadialCoreRegion (G : VerticalGraph) (S₁ S₂ : ℝ → ℂ) (r₁ r₂ : ℝ) : Set (ℝ × ℝ) :=
  (Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂) ∩
    {r | verticalGraphCutValue G (S₁ r.1)-verticalGraphCutValue G (S₂ r.2) ≠ 0}

theorem measurableSet_singleCutRadialCoreRegion (G : VerticalGraph) (S₁ S₂ : ℝ → ℂ)
    (hS₁ : Measurable S₁) (hS₂ : Measurable S₂) (r₁ r₂ : ℝ) :
    MeasurableSet (singleCutRadialCoreRegion G S₁ S₂ r₁ r₂) := by
  have hCut := measurable_verticalGraphCutValue G
  exact (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_eq_fun ((hCut.comp (hS₁.comp measurable_fst)).sub
      (hCut.comp (hS₂.comp measurable_snd))) measurable_const).compl

end
end AggarwalHuang
