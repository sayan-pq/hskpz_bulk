import AggarwalHuang.DysonTwoColorCappedSelfPairSplit
import AggarwalHuang.DysonCommonCappedResidueWindow

/-! # The actual common-window capped contours satisfy the exact two-color self split -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem DysonCommonCappedResidueWindow.two_color_self_pair_split {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ)
    {S₁ S₂ : ℝ → ℂ} {GA GB : VerticalGraph} {r₁ r₂ T P cL cR BA BB MA MB : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (hWindow : DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂)
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA) (hReflectA : ∀ y,GA.path (-y)=conj (GA.path y))
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB) (hReflectB : ∀ y,GB.path (-y)=conj (GB.path y)) :
    let HA := dysonGraphCountIntegrand x t a GA
    let HB := dysonGraphCountIntegrand x t b GB
    let ΔQ := fun z => I*dysonVerticalCountKernel x t a cR z-I*dysonVerticalCountKernel x t b cR z
    nativeReflectedDividedDifferencePair C₁.leftArc C₁.leftArc HA+
      nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc HA-
      nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc HB-
      nativeReflectedDividedDifferencePair C₂.rightArc C₂.rightArc HB=
      (nativeReflectedDividedDifferencePair C₁.leftArc C₁.leftArc HA-
        nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc HA)+
      (nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc HB-
        nativeReflectedDividedDifferencePair C₂.rightArc C₂.rightArc HB)+
      nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc ΔQ+
      nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc ΔQ := by
  apply dyson_two_color_far_self_pair_split_of_source_avoidance x ht a b cR GA GB
    hBA hVA hMA hReflectA hBB hVB hMB hReflectB C₁.leftArc C₂.leftArc C₁.rightArc C₂.rightArc
    (by linarith only [C₂.order]) (by linarith only [C₁.order])
  · rintro z ⟨q,hq,rfl⟩
    exact ⟨hWindow.nodes₂ true q hq,(hWindow.far₂ true q hq).2,
      (C₂.left_data q hq).2.1,(C₂.left_data q hq).2.2⟩
  · rintro z ⟨q,hq,rfl⟩
    exact ⟨hWindow.nodes₁ false q hq,(hWindow.far₁ false q hq).2,
      (C₁.right_data q hq).2.2,(C₁.right_data q hq).2.1⟩

end
end AggarwalHuang
