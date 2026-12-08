import AggarwalHuang.DysonAffineProductIntegrability

/-! # Exact physical nine-piece decomposition for affine-parameterized native contours -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem DysonContourArc.product_integrable_integral_eq_affine_nine_pieces
    {a c d b A C D B : ℝ} (U : DysonContourArc a b) (V : DysonContourArc A B)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hAC : A < C) (hCD : C < D) (hDB : D < B)
    (S T : Fin 3 → ℝ → ℂ) (hS : ∀ i,Differentiable ℝ (S i)) (hSD : ∀ i,Continuous (deriv (S i)))
    (hT : ∀ i,Differentiable ℝ (T i)) (hTD : ∀ i,Continuous (deriv (T i)))
    (s₀ s₁ t₀ t₁ : Fin 3 → ℝ) (hs : ∀ i,s₀ i ≠ s₁ i) (ht : ∀ i,t₀ i ≠ t₁ i)
    (hU : ∀ i,EqOn (fun q => S i (affineIntervalParameter (s₀ i) (s₁ i)
      (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) q)) U.path
      (Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)))
    (hV : ∀ i,EqOn (fun q => T i (affineIntervalParameter (t₀ i) (t₁ i)
      (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) q)) V.path
      (Icc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i)))
    (F : ℂ → ℂ → ℂ)
    (hI : ∀ i j,IntegrableOn (dysonNativeProductKernel
      (c1DysonContourArc (S i) (hS i) (hSD i) (s₀ i) (s₁ i))
      (c1DysonContourArc (T j) (hT j) (hTD j) (t₀ j) (t₁ j)) F)
      (uIcc (s₀ i) (s₁ i) ×ˢ uIcc (t₀ j) (t₁ j)) (volume.prod volume)) :
    Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      U.integral (fun z => V.integral (F z))=
        ∑ i : Fin 3×Fin 3,
          (c1DysonContourArc (S i.1) (hS i.1) (hSD i.1) (s₀ i.1) (s₁ i.1)).integral (fun z =>
            (c1DysonContourArc (T i.2) (hT i.2) (hTD i.2) (t₀ i.2) (t₁ i.2)).integral (F z)) := by
  have hFirst (i : Fin 3) : threePieceIntervalLower a c d i < threePieceIntervalUpper c d b i := by
    fin_cases i
    · exact hac
    · exact hcd
    · exact hdb
  have hSecond (i : Fin 3) : threePieceIntervalLower A C D i < threePieceIntervalUpper C D B i := by
    fin_cases i
    · exact hAC
    · exact hCD
    · exact hDB
  let P := fun i : Fin 3 => orientedAffineDysonContourArc (S i) (hS i) (hSD i) (s₀ i) (s₁ i)
    (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) (hFirst i)
  let Q := fun i : Fin 3 => orientedAffineDysonContourArc (T i) (hT i) (hTD i) (t₀ i) (t₁ i)
    (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) (hSecond i)
  have hPair (i j : Fin 3) : Integrable (dysonNativeProductKernel (P i) (Q j) F)
      ((threePieceIntervalMeasure a c d b i).prod (threePieceIntervalMeasure A C D B j)) :=
    orientedAffineDysonContourArcs_product_integrable (S i) (T j) (hS i) (hSD i) (hT j) (hTD j)
      (hs i) (hFirst i) (ht j) (hSecond j) F (hI i j)
  obtain ⟨hTotal,hIntegral,_⟩ := U.product_integrable_integral_eq_nine_pieces V hac.le hcd.le hdb.le hAC.le hCD.le hDB.le
    P Q hU hV F hPair
  refine ⟨hTotal,hIntegral.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact orientedAffineDysonContourArcs_double_integral_any (S i.1) (T i.2)
    (hS i.1) (hSD i.1) (hT i.2) (hTD i.2) (s₀ i.1) (s₁ i.1)
    (threePieceIntervalLower a c d i.1) (threePieceIntervalUpper c d b i.1) (t₀ i.2) (t₁ i.2)
    (threePieceIntervalLower A C D i.2) (threePieceIntervalUpper C D B i.2) (hFirst i.1) (hSecond i.2) F

end
end AggarwalHuang
