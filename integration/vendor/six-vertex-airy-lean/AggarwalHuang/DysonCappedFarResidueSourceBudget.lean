import AggarwalHuang.DysonResidueNineCellBounds

/-! # The actual enclosing normalized residue sector has the complete nine-block source budget -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonEnclosingContour.normalizedResidue_integral_log_four_of_source_nine_cells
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
    {n : ℕ} (x : Fin n → ℝ) (t ea eb cR cL Pcap : ℝ) (hPcap : 1000000 ≤ Pcap) :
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
      (_hCells : dysonCappedResidueNineCellBounds x GA GB t ea eb cR cL Pcap S₁ S₂
        hS₁ hSD₁ hS₂ hSD₂ C₁ C₂),
      Integrable (dysonNativeProductKernel Γ.upper Δ.upper K)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      Integrable (dysonNativeProductKernel Γ.upper Δ.upper.conjugate K)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      |(Γ.integral (fun z => Δ.integral (K z))).re| ≤ 1000000000000000000*(Real.log Pcap)^4 := by
  intro P Q K hU hV hCells
  have hI (i j : Fin 3) := (hCells (i,j)).1 false
  have hJ (i j : Fin 3) := (hCells (i,j)).1 true
  obtain ⟨hTotal,hTotalStar,hEq⟩ := Γ.normalizedResidue_integral_eq_capped_far_nine_sectors Δ hΓ hΔ
    hac hcd hdb hAC hCD hDB S₁ S₂ hS₁ hSD₁ hS₂ hSD₂ hUpper₁ hUpper₂ GA GB C₁ C₂ hr₁ hr₂ hT₁ hT₂
    hEvenA hEvenB x t ea eb cR cL hU hV hI hJ
  refine ⟨hTotal,hTotalStar,?_⟩
  have hBound : |(Γ.integral (fun z => Δ.integral (K z))).re| ≤
      2*(∑ i : Fin 3 × Fin 3,dysonResidueNineCellBudget
        (1000000000*Real.log Pcap+256) (100000000000000000*(Real.log Pcap)^4)
        (100000000000000000*(Real.log Pcap)^4) (19*Real.log Pcap) (1000*Real.log Pcap) i) := by
    rw [hEq]
    simp only [Complex.ofReal_re,←Finset.sum_sub_distrib,Complex.re_sum,abs_mul,
      show |(2:ℝ)|=2 by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => (hCells i).2))) (by norm_num)
  exact hBound.trans (dyson_residue_nine_source_budget hPcap)

end
end AggarwalHuang
