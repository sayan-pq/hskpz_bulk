import AggarwalHuang.DysonCappedFarFullNativeArc
import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # The actual capped far arms and middle core form three genuine native blocks -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def dysonCappedFarThreeBlocks (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    {GA GB : VerticalGraph} {r T : ℝ} (C : DysonRealCappedFarArcPair S GA GB r T)
    (i : Fin 3) : DysonContourArc (threePieceIntervalLower (-T-1) (-r) r i)
      (threePieceIntervalUpper (-r) r (T+1) i) := by
  exact Fin.cases C.leftArc
    (Fin.cases (c1DysonContourArc S hS hSD (-r) r) (Fin.cases C.rightArc (fun i => Fin.elim0 i))) i

structure DysonCappedFarFullArcData
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    {GA GB : VerticalGraph} {r T : ℝ} (C : DysonRealCappedFarArcPair S GA GB r T) where
  arc : DysonContourArc (-T-1) (T+1)
  block_path : ∀ i : Fin 3,EqOn (dysonCappedFarThreeBlocks S hS hSD C i).path arc.path
    (Icc (threePieceIntervalLower (-T-1) (-r) r i) (threePieceIntervalUpper (-r) r (T+1) i))
  left_start : arc.path (-T-1)=((S (-T)).re:ℂ)
  right_end : arc.path (T+1)=((S T).re:ℂ)
  left_cap : ∀ q ∈ Icc (-T-1) (-T),arc.path q=
    verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)
  radial : ∀ q ∈ Icc (-T) T,arc.path q=S q
  right_cap : ∀ q ∈ Icc T (T+1),arc.path q=
    verticalLinePoint (S T).re (affineIntervalParameter (S T).im 0 T (T+1) q)

theorem exists_dysonCappedFarFullArcData
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    {GA GB : VerticalGraph} {r T : ℝ} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hr : 0 ≤ r) (hT : r < T) : Nonempty (DysonCappedFarFullArcData S hS hSD C) := by
  obtain ⟨U,hLeft,hMid,hRight,hStart,hEnd,hLCap,hRadial,hRCap⟩ := C.exists_full_native_arc S GA GB hS hSD hr hT
  refine ⟨⟨U,?_,hStart,hEnd,hLCap,hRadial,hRCap⟩⟩
  intro i
  fin_cases i
  · exact hLeft
  · exact hMid
  · exact hRight

theorem DysonCappedFarFullArcData.product_integrable_integral_eq_nine_blocks
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    {GA GB : VerticalGraph} {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (D₁ : DysonCappedFarFullArcData S₁ hS₁ hSD₁ C₁) (D₂ : DysonCappedFarFullArcData S₂ hS₂ hSD₂ C₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (K : ℂ → ℂ → ℂ)
    (hI : ∀ i j,Integrable (dysonNativeProductKernel (dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ i)
      (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ j) K)
      ((threePieceIntervalMeasure (-T-1) (-r₂) r₂ (T+1) i).prod
        (threePieceIntervalMeasure (-T-1) (-r₁) r₁ (T+1) j))) :
    Integrable (dysonNativeProductKernel D₂.arc D₁.arc K)
      ((volume.restrict (Ioc (-T-1) (T+1))).prod (volume.restrict (Ioc (-T-1) (T+1)))) ∧
    D₂.arc.integral (fun z => D₁.arc.integral (K z))=
      ∑ i : Fin 3 × Fin 3,(dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ i.1).integral
        (fun z => (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ i.2).integral (K z)) := by
  have hL₁ : -T-1 ≤ -r₁ := by linarith only [C₁.order]
  have hL₂ : -T-1 ≤ -r₂ := by linarith only [C₂.order]
  have hM₁ : -r₁ ≤ r₁ := by linarith only [hr₁]
  have hM₂ : -r₂ ≤ r₂ := by linarith only [hr₂]
  have hR₁ : r₁ ≤ T+1 := by linarith only [C₁.order]
  have hR₂ : r₂ ≤ T+1 := by linarith only [C₂.order]
  obtain ⟨hTotal,hEq,-⟩ := D₂.arc.product_integrable_integral_eq_nine_pieces D₁.arc
    hL₂ hM₂ hR₂ hL₁ hM₁ hR₁ (dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂)
    (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁) D₂.block_path D₁.block_path K hI
  exact ⟨hTotal,hEq⟩

theorem DysonCappedFarFullArcData.reflected_product_integrable_integral_eq_nine_blocks
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    {GA GB : VerticalGraph} {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (D₁ : DysonCappedFarFullArcData S₁ hS₁ hSD₁ C₁) (D₂ : DysonCappedFarFullArcData S₂ hS₂ hSD₂ C₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (K : ℂ → ℂ → ℂ)
    (hI : ∀ i j,Integrable (dysonNativeProductKernel (dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ i)
      (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ j).conjugate K)
      ((threePieceIntervalMeasure (-T-1) (-r₂) r₂ (T+1) i).prod
        (threePieceIntervalMeasure (-T-1) (-r₁) r₁ (T+1) j))) :
    Integrable (dysonNativeProductKernel D₂.arc D₁.arc.conjugate K)
      ((volume.restrict (Ioc (-T-1) (T+1))).prod (volume.restrict (Ioc (-T-1) (T+1)))) ∧
    D₂.arc.integral (fun z => D₁.arc.conjugate.integral (K z))=
      ∑ i : Fin 3 × Fin 3,(dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ i.1).integral
        (fun z => (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ i.2).conjugate.integral (K z)) := by
  have hL₁ : -T-1 ≤ -r₁ := by linarith only [C₁.order]
  have hL₂ : -T-1 ≤ -r₂ := by linarith only [C₂.order]
  have hM₁ : -r₁ ≤ r₁ := by linarith only [hr₁]
  have hM₂ : -r₂ ≤ r₂ := by linarith only [hr₂]
  have hR₁ : r₁ ≤ T+1 := by linarith only [C₁.order]
  have hR₂ : r₂ ≤ T+1 := by linarith only [C₂.order]
  have hReflected (i : Fin 3) :
      EqOn (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ i).conjugate.path D₁.arc.conjugate.path
        (Icc (threePieceIntervalLower (-T-1) (-r₁) r₁ i) (threePieceIntervalUpper (-r₁) r₁ (T+1) i)) := by
    intro q hq
    change star ((dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ i).path q)=star (D₁.arc.path q)
    rw [D₁.block_path i hq]
  obtain ⟨hTotal,hEq,-⟩ := D₂.arc.product_integrable_integral_eq_nine_pieces D₁.arc.conjugate
    hL₂ hM₂ hR₂ hL₁ hM₁ hR₁ (dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂)
    (fun i => (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ i).conjugate) D₂.block_path hReflected K hI
  exact ⟨hTotal,hEq⟩

end
end AggarwalHuang
