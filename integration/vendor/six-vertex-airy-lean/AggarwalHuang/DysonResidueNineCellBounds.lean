import AggarwalHuang.DysonResidueNineBudget
import AggarwalHuang.DysonOriginalMixedResidueBlockBounds
import AggarwalHuang.DysonNormalizedCappedFarCellBounds

/-! # The actual core, mixed and far residue estimates fill the native nine-block matrix -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

def dysonCappedResidueNineCellBounds {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cR cL P : ℝ) (S₁ S₂ : ℝ → ℂ)
    (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂)) {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) : Prop :=
  let U := dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂
  let V := dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁
  let K := dysonNormalizedFullResidueKernel x GA GB t a b cR cL
  ∀ i : Fin 3 × Fin 3,
    (∀ e : Bool,Integrable (dysonNativeProductKernel (U i.1) (if e then (V i.2).conjugate else V i.2) K)
      ((threePieceIntervalMeasure (-T-1) (-r₂) r₂ (T+1) i.1).prod
        (threePieceIntervalMeasure (-T-1) (-r₁) r₁ (T+1) i.2))) ∧
    |((U i.1).integral (fun z => (V i.2).integral (K z))-
      (U i.1).integral (fun z => (V i.2).conjugate.integral (K z))).re| ≤
      dysonResidueNineCellBudget (1000000000*Real.log P+256)
        (100000000000000000*(Real.log P)^4) (100000000000000000*(Real.log P)^4)
        (19*Real.log P) (1000*Real.log P) i

theorem dyson_capped_residue_nine_cell_bounds_of_actual_blocks {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re) (t a b cR cL P : ℝ)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂)) {r₁ r₂ T : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) :
    let K := dysonNormalizedFullResidueKernel x GA GB t a b cR cL
    let M₁ := c1DysonContourArc S₁ hS₁ hSD₁ (-r₁) r₁
    let M₂ := c1DysonContourArc S₂ hS₂ hSD₂ (-r₂) r₂
    ∀ (_hCoreI : ∀ e : Bool,IntegrableOn (dysonNativeProductKernel M₂ (if e then M₁.conjugate else M₁) K)
      (Icc (-r₂) r₂ ×ˢ Icc (-r₁) r₁) (volume.prod volume))
      (_hCoreB : |(M₂.integral (fun z => M₁.integral (K z))-M₂.integral (fun z => M₁.conjugate.integral (K z))).re| ≤
        1000000000*Real.log P+256)
      (_hFirst : ∀ left,dysonOriginalFirstMixedResidueCellBound x GA GB t a b cR cL S₁ r₁ P (C₂.selectArc left))
      (_hSecond : ∀ left,dysonOriginalSecondMixedResidueCellBound x GA GB t a b cR cL S₂ r₂ P (C₁.selectArc left))
      (_hFarI : ∀ left₂ left₁ e : Bool,IntegrableOn (dysonNativeProductKernel (C₂.selectArc left₂)
        (if e then (C₁.selectArc left₁).conjugate else C₁.selectArc left₁) K)
        (Icc (if left₂ then -T-1 else r₂) (if left₂ then -r₂ else T+1) ×ˢ
          Icc (if left₁ then -T-1 else r₁) (if left₁ then -r₁ else T+1)) (volume.prod volume))
      (_hFarB : ∀ left₂ left₁ : Bool,
        |((C₂.selectArc left₂).integral (fun z => (C₁.selectArc left₁).integral (K z))-
          (C₂.selectArc left₂).integral (fun z => (C₁.selectArc left₁).conjugate.integral (K z))).re| ≤
          if left₂=left₁ then 0 else if left₂ then 19*Real.log P else 1000*Real.log P),
      dysonCappedResidueNineCellBounds x GA GB t a b cR cL P S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ C₁ C₂ := by
  intro K M₁ M₂ hCoreI hCoreB hFirst hSecond hFarI hFarB
  have hFirstBlock (left : Bool) := dyson_original_first_mixed_bound_native_blocks x GA GB t a b cR cL
    S₁ hS₁ hSD₁ hr₁ (show (if left then -T-1 else r₂) ≤ (if left then -r₂ else T+1) from by
      cases left <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith only [C₂.order])
    (C₂.selectArc left) (hFirst left)
  have hSecondBlock (left : Bool) := dyson_original_second_mixed_bound_native_blocks x GA GB hEvenA hEvenB t a b cR cL
    S₂ hS₂ hSD₂ hr₂ (show (if left then -T-1 else r₁) ≤ (if left then -r₁ else T+1) from by
      cases left <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith only [C₁.order])
    (C₁.selectArc left) (hSecond left)
  have hToIoc {α β γ δ : ℝ} {U : DysonContourArc α β} {V : DysonContourArc γ δ}
      (hI : IntegrableOn (dysonNativeProductKernel U V K) (Icc α β ×ˢ Icc γ δ) (volume.prod volume)) :
      Integrable (dysonNativeProductKernel U V K)
        ((volume.restrict (Ioc α β)).prod (volume.restrict (Ioc γ δ))) := by
    simpa only [IntegrableOn,restrict_Ioc_eq_restrict_Icc,Measure.prod_restrict] using hI
  have hLeft₁ : dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ 0 = C₁.leftArc := rfl
  have hCore₁ : dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ 1 = M₁ := rfl
  have hRight₁ : dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ 2 = C₁.rightArc := rfl
  have hLeft₂ : dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ 0 = C₂.leftArc := rfl
  have hCore₂ : dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ 1 = M₂ := rfl
  have hRight₂ : dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ 2 = C₂.rightArc := rfl
  dsimp only [dysonCappedResidueNineCellBounds]
  intro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact ⟨fun e => hToIoc (hFarI true true e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! hFarB true true⟩
  · exact ⟨fun e => hToIoc ((hFirstBlock true).1 e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! (hFirstBlock true).2⟩
  · exact ⟨fun e => hToIoc (hFarI true false e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! hFarB true false⟩
  · exact ⟨fun e => hToIoc ((hSecondBlock true).1 e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! (hSecondBlock true).2⟩
  · exact ⟨fun e => hToIoc (hCoreI e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! hCoreB⟩
  · exact ⟨fun e => hToIoc ((hSecondBlock false).1 e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! (hSecondBlock false).2⟩
  · exact ⟨fun e => hToIoc (hFarI false true e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! hFarB false true⟩
  · exact ⟨fun e => hToIoc ((hFirstBlock false).1 e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! (hFirstBlock false).2⟩
  · exact ⟨fun e => hToIoc (hFarI false false e),by simpa [dysonResidueNineCellBudget,DysonRealCappedFarArcPair.selectArc,K,M₁,M₂,hLeft₁,hCore₁,hRight₁,hLeft₂,hCore₂,hRight₂] using! hFarB false false⟩

end
end AggarwalHuang
