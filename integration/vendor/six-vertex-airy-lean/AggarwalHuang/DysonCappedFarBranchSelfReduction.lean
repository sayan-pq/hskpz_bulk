import AggarwalHuang.DysonCappedOneColorFarSelfRemainder
import AggarwalHuang.DysonCappedColoredBranchCorrection
import AggarwalHuang.DysonDistinctAscentRightCorrection

/-! # The exact remaining two-color far-self combination and its coefficient

The reciprocity hypotheses in this finite algebraic leaf are equalities, not
rate assumptions. Analytic capped reciprocity is supplied separately. The two
one-color remainders have the same sign.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_capped_branch_correction_exact_far_self_split {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (GA GB : VerticalGraph)
    {S₁ S₂ : ℝ → ℂ} {r₁ r₂ T j k l u : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (CL : DysonContourArc j k) (CR : DysonContourArc l u)
    (hLeftReciprocity : nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc
        (dysonGraphCountIntegrand x t a GA)=
      -nativeReflectedDividedDifferencePair C₂.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA)-
        nativeReflectedEndpointLogPair C₂.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA))
    (hRightReciprocity : nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc
        (dysonGraphCountIntegrand x t b GB)=
      -nativeReflectedDividedDifferencePair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)-
        nativeRightReflectedEndpointLogPair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB))
    (hLeftPolarization : 2*nativeReflectedDividedDifferencePair C₂.leftArc C₁.leftArc
        (dysonGraphCountIntegrand x t a GA)=
      nativeReflectedDividedDifferencePair C₁.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA)+
      nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA)-
      nativeReflectedDividedDifferencePair CL CL (dysonGraphCountIntegrand x t a GA))
    (hRightPolarization : 2*nativeReflectedDividedDifferencePair C₁.rightArc C₂.rightArc
        (dysonGraphCountIntegrand x t b GB)=
      nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB)+
      nativeReflectedDividedDifferencePair C₂.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)-
      nativeReflectedDividedDifferencePair CR CR (dysonGraphCountIntegrand x t b GB)) :
    2*(nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)-
        nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA))=
      dysonCappedColoredFarSelfCombination x t a b GA GB C₁ C₂+
      (nativeReflectedDividedDifferencePair CR CR (dysonGraphCountIntegrand x t b GB)-
        nativeReflectedDividedDifferencePair CL CL (dysonGraphCountIntegrand x t a GA))+
      2*(nativeReflectedEndpointLogPair C₂.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA)-
        nativeRightReflectedEndpointLogPair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)) := by
  unfold dysonCappedColoredFarSelfCombination
  linear_combination 2*hRightReciprocity-2*hLeftReciprocity-hRightPolarization+hLeftPolarization

theorem dyson_capped_branch_correction_prefactor_far_self_split {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) (a b : ℝ) (GA GB : VerticalGraph)
    {S₁ S₂ : ℝ → ℂ} {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) (Error : ℂ)
    (hExact : 2*(nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc
        (dysonGraphCountIntegrand x t b GB)-nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc
        (dysonGraphCountIntegrand x t a GA))=
      dysonCappedColoredFarSelfCombination x t a b GA GB C₁ C₂+Error) :
    ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        dysonCappedCovarianceBranchCorrection x t a b GA GB C₁ C₂=
      (-I/(16*(Real.pi:ℂ)^3))*(dysonCappedColoredFarSelfCombination x t a b GA GB C₁ C₂+Error) := by
  rw [dyson_capped_covariance_branchCorrection_with_prefactor x ht a b GA GB C₁ C₂]
  rw [←hExact]
  ring

/-- The exact residual retains both one-color terms with a plus sign. -/
theorem dyson_capped_branch_correction_remainder_identity {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) (a b : ℝ) (GA GB : VerticalGraph)
    {S₁ S₂ : ℝ → ℂ} {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) (Error : ℂ)
    (hExact : 2*(nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc
        (dysonGraphCountIntegrand x t b GB)-nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc
        (dysonGraphCountIntegrand x t a GA))=
      dysonCappedColoredFarSelfCombination x t a b GA GB C₁ C₂+Error) :
    ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        dysonCappedCovarianceBranchCorrection x t a b GA GB C₁ C₂-
      (-I/(16*(Real.pi:ℂ)^3))*(dysonCappedOneColorFarSelfRemainder x t a GA C₁+
        dysonCappedOneColorFarSelfRemainder x t b GB C₂)=
      (-I/(16*(Real.pi:ℂ)^3))*(dysonCappedColoredFarSelfCombination x t a b GA GB C₁ C₂-
        (dysonCappedOneColorFarSelfRemainder x t a GA C₁+
          dysonCappedOneColorFarSelfRemainder x t b GB C₂)+Error) := by
  rw [dyson_capped_branch_correction_prefactor_far_self_split x ht a b GA GB C₁ C₂ Error hExact]
  ring

end
end AggarwalHuang
