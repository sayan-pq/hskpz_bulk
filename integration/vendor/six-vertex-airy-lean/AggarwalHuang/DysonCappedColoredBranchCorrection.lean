import AggarwalHuang.DysonRightReflectedBranchCorrection
import AggarwalHuang.DysonCommonCappedResidueWindow

/-! # Original observation colors and signs on the same finite capped arms -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def dysonCappedCovarianceBranchCorrection {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    {S₁ S₂ : ℝ → ℂ} (GA GB : VerticalGraph) {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) : ℂ :=
  (2*Real.pi*I:ℂ)*(t:ℂ)^2*
    (nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)-
      nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA))

theorem dyson_capped_right_original_colored_coefficient {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ)
    {S₁ S₂ : ℝ → ℂ} (GA GB : VerticalGraph) {r₁ r₂ T P cL cR BB MB : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (hWindow : DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB) (hReflectB : ∀ y,GB.path (-y)=conj (GB.path y)) :
    conj (-(2*Real.pi*I:ℂ)*(t:ℂ)^2*
      nativeOriginalColoredBranchCorrectionPair (fun i => -x i) t (-b) (-a) GB.negConj
        C₁.rightArc.negConj C₂.rightArc.negConj)=
      (2*Real.pi*I:ℂ)*(t:ℂ)^2*
        nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB) := by
  apply conj_original_colored_right_coefficient_of_nodes x ht b a GB hBB hVB hMB hReflectB
    (show r₁ ≤ T+1 by linarith only [C₁.order])
    (show r₂ ≤ T+1 by linarith only [C₂.order]) C₁.rightArc C₂.rightArc
  · exact hWindow.nodes₁ false
  · intro q hq
    exact (C₁.right_data q hq).2.1.ne
  · intro q hq
    exact (C₂.right_data q hq).2.2.ne

theorem dyson_capped_covariance_branchCorrection_eq_original_colors {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ)
    {S₁ S₂ : ℝ → ℂ} (GA GB : VerticalGraph) {r₁ r₂ T P cL cR BA MA BB MB : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (hWindow : DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂)
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA) (hReflectA : ∀ y,GA.path (-y)=conj (GA.path y))
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB) (hReflectB : ∀ y,GB.path (-y)=conj (GB.path y)) :
    -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        nativeOriginalColoredBranchCorrectionPair x t a b GA C₂.leftArc C₁.leftArc+
      conj (-(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        nativeOriginalColoredBranchCorrectionPair (fun i => -x i) t (-b) (-a) GB.negConj
          C₁.rightArc.negConj C₂.rightArc.negConj)=
      dysonCappedCovarianceBranchCorrection x t a b GA GB C₁ C₂ := by
  have hLeft := nativeOriginalColoredBranchCorrectionPair_eq_count_correction_pair_of_nodes x ht a b GA
    hBA hVA hMA hReflectA
    (show -T-1 ≤ -r₂ by linarith only [C₂.order])
    (show -T-1 ≤ -r₁ by linarith only [C₁.order]) C₂.leftArc C₁.leftArc
    (hWindow.nodes₂ true)
    (fun q hq => (C₂.left_data q hq).2.1.ne')
    (fun q hq => (C₁.left_data q hq).2.2.ne')
  rw [hLeft,dyson_capped_right_original_colored_coefficient x ht a b GA GB C₁ C₂ hWindow hBB hVB hMB hReflectB]
  unfold dysonCappedCovarianceBranchCorrection
  ring

theorem dyson_covariance_branch_coefficient (t : ℝ) (ht : t ≠ 0) :
    ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*(2*Real.pi*I:ℂ)*(t:ℂ)^2=
      -I/(8*(Real.pi:ℂ)^3) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  push_cast
  field_simp [hπ,htC,I_ne_zero]
  simp only [I_sq]
  ring

theorem dyson_capped_covariance_branchCorrection_with_prefactor {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) (a b : ℝ)
    {S₁ S₂ : ℝ → ℂ} (GA GB : VerticalGraph) {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) :
    ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
      dysonCappedCovarianceBranchCorrection x t a b GA GB C₁ C₂=
      (-I/(8*(Real.pi:ℂ)^3))*
        (nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)-
          nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA)) := by
  unfold dysonCappedCovarianceBranchCorrection
  rw [←mul_assoc,←mul_assoc,dyson_covariance_branch_coefficient t ht]

end
end AggarwalHuang
