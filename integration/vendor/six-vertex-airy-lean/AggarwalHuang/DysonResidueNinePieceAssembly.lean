import AggarwalHuang.DysonNormalizedResidueKernelArms
import AggarwalHuang.DysonNativeProductConjugation

/-! # Exact nine-block and reflected assembly of the normalized residue product -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonEnclosingContour.normalizedResidue_integral_eq_nine_two_real_sectors
    {l c d r L C D R : ℝ}
    (Γ : DysonEnclosingContour l r) (Δ : DysonEnclosingContour L R)
    (hΓ : Γ.lower=Γ.upper.conjugate) (hΔ : Δ.lower=Δ.upper.conjugate)
    (hlc : l ≤ c) (hcd : c ≤ d) (hdr : d ≤ r)
    (hLC : L ≤ C) (hCD : C ≤ D) (hDR : D ≤ R)
    (P : ∀ i : Fin 3,DysonContourArc (threePieceIntervalLower l c d i) (threePieceIntervalUpper c d r i))
    (Q : ∀ i : Fin 3,DysonContourArc (threePieceIntervalLower L C D i) (threePieceIntervalUpper C D R i))
    (hP : ∀ i,EqOn (P i).path Γ.upper.path
      (Icc (threePieceIntervalLower l c d i) (threePieceIntervalUpper c d r i)))
    (hQ : ∀ i,EqOn (Q i).path Δ.upper.path
      (Icc (threePieceIntervalLower L C D i) (threePieceIntervalUpper C D R i)))
    {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re) (t a b cR cL : ℝ)
    (hI : ∀ i j,Integrable (dysonNativeProductKernel (P i) (Q j)
      (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
      ((threePieceIntervalMeasure l c d r i).prod (threePieceIntervalMeasure L C D R j)))
    (hJ : ∀ i j,Integrable (dysonNativeProductKernel (P i) (Q j).conjugate
      (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
      ((threePieceIntervalMeasure l c d r i).prod (threePieceIntervalMeasure L C D R j))) :
    let K := dysonNormalizedFullResidueKernel x GA GB t a b cR cL
    Integrable (dysonNativeProductKernel Γ.upper Δ.upper K)
      ((volume.restrict (Ioc l r)).prod (volume.restrict (Ioc L R))) ∧
    Integrable (dysonNativeProductKernel Γ.upper Δ.upper.conjugate K)
      ((volume.restrict (Ioc l r)).prod (volume.restrict (Ioc L R))) ∧
    Γ.integral (fun z => Δ.integral (K z))=
      (((2:ℝ)*((∑ i : Fin 3 × Fin 3,(P i.1).integral (fun z => (Q i.2).integral (K z)))-
        (∑ i : Fin 3 × Fin 3,(P i.1).integral (fun z => (Q i.2).conjugate.integral (K z)))).re:ℝ):ℂ) := by
  intro K
  obtain ⟨hUU,hSumUU,-⟩ := Γ.upper.product_integrable_integral_eq_nine_pieces Δ.upper
    hlc hcd hdr hLC hCD hDR P Q hP hQ K hI
  have hQConj (i : Fin 3) : EqOn (Q i).conjugate.path Δ.upper.conjugate.path
      (Icc (threePieceIntervalLower L C D i) (threePieceIntervalUpper C D R i)) := by
    intro q hq
    change conj ((Q i).path q)=conj (Δ.upper.path q)
    rw [hQ i hq]
  obtain ⟨hUL,hSumUL,-⟩ := Γ.upper.product_integrable_integral_eq_nine_pieces Δ.upper.conjugate
    hlc hcd hdr hLC hCD hDR P (fun i => (Q i).conjugate) hP hQConj K hJ
  refine ⟨hUU,hUL,?_⟩
  have hReal := Γ.integral_integral_eq_two_real_sectors_of_upper_product_integrable
    (hlc.trans (hcd.trans hdr)) (hLC.trans (hCD.trans hDR)) Δ hΓ hΔ K
    (dysonNormalizedFullResidueKernel_conj x GA GB hEvenA hEvenB t a b cR cL) hUU hUL
  rw [hΔ,hSumUU,hSumUL] at hReal
  exact hReal

theorem DysonEnclosingContour.normalizedResidue_integral_real_abs_le_nine_budgets
    {l c d r L C D R : ℝ}
    (Γ : DysonEnclosingContour l r) (Δ : DysonEnclosingContour L R)
    (hΓ : Γ.lower=Γ.upper.conjugate) (hΔ : Δ.lower=Δ.upper.conjugate)
    (hlc : l ≤ c) (hcd : c ≤ d) (hdr : d ≤ r)
    (hLC : L ≤ C) (hCD : C ≤ D) (hDR : D ≤ R)
    (P : ∀ i : Fin 3,DysonContourArc (threePieceIntervalLower l c d i) (threePieceIntervalUpper c d r i))
    (Q : ∀ i : Fin 3,DysonContourArc (threePieceIntervalLower L C D i) (threePieceIntervalUpper C D R i))
    (hP : ∀ i,EqOn (P i).path Γ.upper.path
      (Icc (threePieceIntervalLower l c d i) (threePieceIntervalUpper c d r i)))
    (hQ : ∀ i,EqOn (Q i).path Δ.upper.path
      (Icc (threePieceIntervalLower L C D i) (threePieceIntervalUpper C D R i)))
    {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re) (t a b cR cL : ℝ)
    (hI : ∀ i j,Integrable (dysonNativeProductKernel (P i) (Q j)
      (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
      ((threePieceIntervalMeasure l c d r i).prod (threePieceIntervalMeasure L C D R j)))
    (hJ : ∀ i j,Integrable (dysonNativeProductKernel (P i) (Q j).conjugate
      (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
      ((threePieceIntervalMeasure l c d r i).prod (threePieceIntervalMeasure L C D R j)))
    (B : Fin 3 × Fin 3 → ℝ)
    (hB : ∀ i : Fin 3 × Fin 3,
      |((P i.1).integral (fun z => (Q i.2).integral (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))-
        (P i.1).integral (fun z => (Q i.2).conjugate.integral (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))).re| ≤ B i) :
    |(Γ.integral (fun z => Δ.integral (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))).re| ≤
      2*∑ i : Fin 3 × Fin 3,B i := by
  have hAssembly := (Γ.normalizedResidue_integral_eq_nine_two_real_sectors Δ hΓ hΔ hlc hcd hdr hLC hCD hDR
    P Q hP hQ x GA GB hEvenA hEvenB t a b cR cL hI hJ).2.2
  rw [hAssembly]
  simp only [Complex.ofReal_re,←Finset.sum_sub_distrib,Complex.re_sum,abs_mul,
    show |(2:ℝ)|=2 by norm_num]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hB i))) (by norm_num)

end
end AggarwalHuang
