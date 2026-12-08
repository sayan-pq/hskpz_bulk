import AggarwalHuang.DysonCappedFarBranchSelfReduction

/-! # The bounded cutoff connectors may use opposite color orders on the two sides -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_capped_branch_correction_exact_oriented_connector_split {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (GA GB : VerticalGraph)
    {S₁ S₂ : ℝ → ℂ} {r₁ r₂ T j k l u : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (CL : DysonContourArc j k) (CR : DysonContourArc l u)
    (hLeftReciprocity : nativeReflectedBranchCorrectionPair C₁.leftArc C₂.leftArc
        (dysonGraphCountIntegrand x t a GA)=
      -nativeReflectedDividedDifferencePair C₁.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA)-
        nativeReflectedEndpointLogPair C₁.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA))
    (hRightReciprocity : nativeRightReflectedBranchCorrectionPair C₂.rightArc C₁.rightArc
        (dysonGraphCountIntegrand x t b GB)=
      -nativeReflectedDividedDifferencePair C₂.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB)-
        nativeRightReflectedEndpointLogPair C₂.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB))
    (hLeftPolarization : 2*nativeReflectedDividedDifferencePair C₁.leftArc C₂.leftArc
        (dysonGraphCountIntegrand x t a GA)=
      nativeReflectedDividedDifferencePair C₁.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA)+
      nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA)-
      nativeReflectedDividedDifferencePair CL CL (dysonGraphCountIntegrand x t a GA))
    (hRightPolarization : 2*nativeReflectedDividedDifferencePair C₂.rightArc C₁.rightArc
        (dysonGraphCountIntegrand x t b GB)=
      nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB)+
      nativeReflectedDividedDifferencePair C₂.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)-
      nativeReflectedDividedDifferencePair CR CR (dysonGraphCountIntegrand x t b GB)) :
    2*(nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)-
        nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA))=
      dysonCappedColoredFarSelfCombination x t a b GA GB C₁ C₂+
      (nativeReflectedDividedDifferencePair CR CR (dysonGraphCountIntegrand x t b GB)-
        nativeReflectedDividedDifferencePair CL CL (dysonGraphCountIntegrand x t a GA))+
      2*(nativeReflectedEndpointLogPair C₁.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA)-
        nativeRightReflectedEndpointLogPair C₂.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB)) := by
  have hSL : nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA)=
      nativeReflectedBranchCorrectionPair C₁.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA) := by
    unfold nativeReflectedBranchCorrectionPair
    ring
  have hSR : nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)=
      nativeRightReflectedBranchCorrectionPair C₂.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB) := by
    unfold nativeRightReflectedBranchCorrectionPair
    ring
  rw [hSL,hSR]
  unfold dysonCappedColoredFarSelfCombination
  linear_combination 2*hRightReciprocity-2*hLeftReciprocity-hRightPolarization+hLeftPolarization

end
end AggarwalHuang
