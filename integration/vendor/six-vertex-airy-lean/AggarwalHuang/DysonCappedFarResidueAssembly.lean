import AggarwalHuang.DysonCappedFarParameterTransfer
import AggarwalHuang.DysonResidueNinePieceAssembly

/-! # The actual enclosing residue product is the retained capped far/core nine-block sum -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonEnclosingContour.normalizedResidue_integral_eq_capped_far_nine_sectors
    {a c d b A C D B : ℝ} (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour A B)
    (hΓ : Γ.lower=Γ.upper.conjugate) (hΔ : Δ.lower=Δ.upper.conjugate)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hAC : A < C) (hCD : C < D) (hDB : D < B)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (GA GB : VerticalGraph) {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hT₁ : r₁ < T) (hT₂ : r₂ < T)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {n : ℕ} (x : Fin n → ℝ) (t ea eb cR cL : ℝ) :
    let P := dysonCappedPhysicalPieces S₂ hS₂ hSD₂ (-T) T (S₂ (-T)) (S₂ T)
    let Q := dysonCappedPhysicalPieces S₁ hS₁ hSD₁ (-T) T (S₁ (-T)) (S₁ T)
    let K := dysonNormalizedFullResidueKernel x GA GB t ea eb cR cL
    ∀ (_hU : ∀ i,EqOn (fun q => (P i).2.2.path
      (affineIntervalParameter (P i).1 (P i).2.1
        (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) q)) Γ.upper.path
      (Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)))
      (_hV : ∀ i,EqOn (fun q => (Q i).2.2.path
      (affineIntervalParameter (Q i).1 (Q i).2.1
        (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) q)) Δ.upper.path
      (Icc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i)))
      (_hI : ∀ i j,Integrable (dysonNativeProductKernel (dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ i)
        (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ j) K)
        ((threePieceIntervalMeasure (-T-1) (-r₂) r₂ (T+1) i).prod
          (threePieceIntervalMeasure (-T-1) (-r₁) r₁ (T+1) j)))
      (_hJ : ∀ i j,Integrable (dysonNativeProductKernel (dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ i)
        (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ j).conjugate K)
        ((threePieceIntervalMeasure (-T-1) (-r₂) r₂ (T+1) i).prod
          (threePieceIntervalMeasure (-T-1) (-r₁) r₁ (T+1) j))),
      Integrable (dysonNativeProductKernel Γ.upper Δ.upper K)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      Integrable (dysonNativeProductKernel Γ.upper Δ.upper.conjugate K)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      Γ.integral (fun z => Δ.integral (K z))=
        (((2:ℝ)*((∑ i : Fin 3 × Fin 3,(dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ i.1).integral
          (fun z => (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ i.2).integral (K z)))-
          (∑ i : Fin 3 × Fin 3,(dysonCappedFarThreeBlocks S₂ hS₂ hSD₂ C₂ i.1).integral
          (fun z => (dysonCappedFarThreeBlocks S₁ hS₁ hSD₁ C₁ i.2).conjugate.integral (K z)))).re:ℝ):ℂ) := by
  intro P Q K hU hV hI hJ
  have hT : 0 < T := hr₁.trans_lt hT₁
  obtain ⟨D₁⟩ := exists_dysonCappedFarFullArcData S₁ hS₁ hSD₁ C₁ hr₁ hT₁
  obtain ⟨D₂⟩ := exists_dysonCappedFarFullArcData S₂ hS₂ hSD₂ C₂ hr₂ hT₂
  obtain ⟨hWhole,hNine⟩ := D₁.product_integrable_integral_eq_nine_blocks S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ C₁ C₂ D₂ hr₁ hr₂ K hI
  obtain ⟨hWholeStar,hNineStar⟩ := D₁.reflected_product_integrable_integral_eq_nine_blocks
    S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ C₁ C₂ D₂ hr₁ hr₂ K hJ
  obtain ⟨hTarget,hTransfer⟩ := cappedFar_product_transfer_to_actual_capped_arcs Γ.upper Δ.upper
    hac hcd hdb hAC hCD hDB S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hT hUpper₁ hUpper₂ C₁ C₂ D₁ D₂ false false
    hU hV K hWhole
  have hVStar (i : Fin 3) : EqOn (fun q => (Q i).2.2.conjugate.path
      (affineIntervalParameter (Q i).1 (Q i).2.1
        (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) q)) Δ.upper.conjugate.path
      (Icc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i)) := by
    intro q hq
    change star ((Q i).2.2.path (affineIntervalParameter (Q i).1 (Q i).2.1
      (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) q))=star (Δ.upper.path q)
    exact congrArg star (hV i hq)
  obtain ⟨hTargetStar,hTransferStar⟩ := cappedFar_product_transfer_to_actual_capped_arcs Γ.upper Δ.upper.conjugate
    hac hcd hdb hAC hCD hDB S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hT hUpper₁ hUpper₂ C₁ C₂ D₁ D₂ false true
    hU hVStar K hWholeStar
  simp only [Bool.false_eq_true,if_false,if_true] at hTransfer hTransferStar
  refine ⟨hTarget,hTargetStar,?_⟩
  have hReal := Γ.integral_integral_eq_two_real_sectors_of_upper_product_integrable
    (hac.le.trans (hcd.le.trans hdb.le)) (hAC.le.trans (hCD.le.trans hDB.le)) Δ hΓ hΔ K
    (dysonNormalizedFullResidueKernel_conj x GA GB hEvenA hEvenB t ea eb cR cL) hTarget hTargetStar
  rw [hΔ,hTransfer,hTransferStar,hNine,hNineStar] at hReal
  exact hReal

end
end AggarwalHuang
