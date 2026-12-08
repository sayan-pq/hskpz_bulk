import AggarwalHuang.ClosingStripNativeCoordinates
import AggarwalHuang.RadialFarEndpointLogTransfer
import AggarwalHuang.NativeFourRegionLimit

/-! # Close cap, compact core and the two real-gap far arms cover the native contour -/
namespace AggarwalHuang
open Set Complex Filter MeasureTheory
open scoped Topology
noncomputable section

def closingNativeFarRegion (S : ℝ → ℂ) (T : ℝ) (capLeft : Bool) (U R : ℝ)
    (outerLeft : Bool) : Set ℝ :=
  radialFarArm R outerLeft ∩ Icc (-T) T ∩
    {r | if capLeft then U/2 ≤ (S r).re else (S r).re ≤ U/2}

theorem closing_native_four_region_cover (S : ℝ → ℂ) (T U R : ℝ) (capLeft : Bool)
    (hSide : if capLeft then U ≤ 0 else 0 ≤ U) :
    Icc (-T) T ⊆ closingNativeOuterRegion S T capLeft (|U|/2) ∪ Icc (-R) R ∪
      closingNativeFarRegion S T capLeft U R true ∪ closingNativeFarRegion S T capLeft U R false := by
  intro r hr
  by_cases hNear : S r ∈ realClosingStrip capLeft (|U|/2)
  · exact Or.inl (Or.inl (Or.inl ⟨hr,hNear⟩))
  by_cases hCore : r ∈ Icc (-R) R
  · exact Or.inl (Or.inl (Or.inr hCore))
  have hFarReal : if capLeft then U/2 ≤ (S r).re else (S r).re ≤ U/2 := by
    cases capLeft
    · change 0 ≤ U at hSide
      change ¬ |U|/2 ≤ (S r).re at hNear
      rw [abs_of_nonneg hSide] at hNear
      exact (not_le.mp hNear).le
    · change U ≤ 0 at hSide
      change ¬ (S r).re ≤ -(|U|/2) at hNear
      rw [abs_of_nonpos hSide] at hNear
      simp only [neg_div,neg_neg] at hNear
      exact (not_le.mp hNear).le
  by_cases hLeft : r < -R
  · exact Or.inl (Or.inr ⟨⟨hLeft,hr⟩,hFarReal⟩)
  · have hRight : R < r := lt_of_not_ge (fun h => hCore ⟨not_lt.mp hLeft,h⟩)
    exact Or.inr ⟨⟨hRight,hr⟩,hFarReal⟩

theorem closing_native_full_window_limit_of_four_regions
    {α : Type*} {l : Filter α} (S : ℝ → ℂ) (T U h : α → ℝ) (R : ℝ) (capLeft : Bool)
    (F : α → ℝ × ℝ → ℂ)
    (hSide : ∀ᶠ q in l,if capLeft then U q ≤ 0 else 0 ≤ U q)
    (hNear :
      (∀ᶠ q in l,Integrable (F q) ((volume.restrict (Icc 0 (h q))).prod
        (volume.restrict (closingNativeOuterRegion S (T q) capLeft (|U q|/2))))) ∧
      Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (Icc 0 (h q))).prod
        (volume.restrict (closingNativeOuterRegion S (T q) capLeft (|U q|/2)))) l (𝓝 0))
    (hCore :
      (∀ᶠ q in l,Integrable (F q) ((volume.restrict (Icc 0 (h q))).prod (volume.restrict (Icc (-R) R)))) ∧
      Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (Icc 0 (h q))).prod (volume.restrict (Icc (-R) R))) l (𝓝 0))
    (hFar : ∀ outerLeft : Bool,
      (∀ᶠ q in l,Integrable (F q) ((volume.restrict (Icc 0 (h q))).prod
        (volume.restrict (closingNativeFarRegion S (T q) capLeft (U q) R outerLeft)))) ∧
      Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (Icc 0 (h q))).prod
        (volume.restrict (closingNativeFarRegion S (T q) capLeft (U q) R outerLeft))) l (𝓝 0)) :
    (∀ᶠ q in l,Integrable (F q) ((volume.restrict (Icc 0 (h q))).prod (volume.restrict (Icc (-T q) (T q))))) ∧
    Tendsto (fun q => ∫ p,‖F q p‖ ∂(volume.restrict (Icc 0 (h q))).prod (volume.restrict (Icc (-T q) (T q)))) l (𝓝 0) ∧
    Tendsto (fun q => ∫ p,F q p ∂(volume.restrict (Icc 0 (h q))).prod (volume.restrict (Icc (-T q) (T q)))) l (𝓝 0) := by
  exact native_product_four_region_tendsto_zero
    (fun q => Icc 0 (h q)) (fun q => Icc (-T q) (T q))
    (fun q => closingNativeOuterRegion S (T q) capLeft (|U q|/2)) (fun _ => Icc (-R) R)
    (fun q => closingNativeFarRegion S (T q) capLeft (U q) R true)
    (fun q => closingNativeFarRegion S (T q) capLeft (U q) R false) F
    (hSide.mono fun q hq => closing_native_four_region_cover S (T q) (U q) R capLeft hq)
    hNear.1 hCore.1 (hFar true).1 (hFar false).1
    hNear.2 hCore.2 (hFar true).2 (hFar false).2

end
end AggarwalHuang
