import AggarwalHuang.DysonRegularPhysicalPiecesInverse

/-! # Two actual native parametrizations of the same regular pieces have the same product -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.product_transfer_of_same_regular_pieces
    {a c d b A C D B a' c' d' b' A' C' D' B' : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc A B)
    (U' : DysonContourArc a' b') (V' : DysonContourArc A' B')
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hAC : A < C) (hCD : C < D) (hDB : D < B)
    (hac' : a' < c') (hcd' : c' < d') (hdb' : d' < b')
    (hAC' : A' < C') (hCD' : C' < D') (hDB' : D' < B')
    (P Q : Fin 3 → (Σ l : ℝ,Σ r : ℝ,DysonContourArc l r))
    (hP : ∀ i,Differentiable ℝ (P i).2.2.path ∧ Continuous (deriv (P i).2.2.path) ∧
      ∀ r,deriv (P i).2.2.path r=(P i).2.2.velocity r)
    (hQ : ∀ i,Differentiable ℝ (Q i).2.2.path ∧ Continuous (deriv (Q i).2.2.path) ∧
      ∀ r,deriv (Q i).2.2.path r=(Q i).2.2.velocity r)
    (hs : ∀ i,(P i).1 ≠ (P i).2.1) (ht : ∀ i,(Q i).1 ≠ (Q i).2.1)
    (hU : ∀ i,EqOn (fun q => (P i).2.2.path (affineIntervalParameter (P i).1 (P i).2.1
      (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) q)) U.path
      (Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)))
    (hV : ∀ i,EqOn (fun q => (Q i).2.2.path (affineIntervalParameter (Q i).1 (Q i).2.1
      (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) q)) V.path
      (Icc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i)))
    (hU' : ∀ i,EqOn (fun q => (P i).2.2.path (affineIntervalParameter (P i).1 (P i).2.1
      (threePieceIntervalLower a' c' d' i) (threePieceIntervalUpper c' d' b' i) q)) U'.path
      (Icc (threePieceIntervalLower a' c' d' i) (threePieceIntervalUpper c' d' b' i)))
    (hV' : ∀ i,EqOn (fun q => (Q i).2.2.path (affineIntervalParameter (Q i).1 (Q i).2.1
      (threePieceIntervalLower A' C' D' i) (threePieceIntervalUpper C' D' B' i) q)) V'.path
      (Icc (threePieceIntervalLower A' C' D' i) (threePieceIntervalUpper C' D' B' i)))
    (F : ℂ → ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B)))) :
    Integrable (dysonNativeProductKernel U' V' F)
      ((volume.restrict (Ioc a' b')).prod (volume.restrict (Ioc A' B'))) ∧
    U'.integral (fun z => V'.integral (F z))=U.integral (fun z => V.integral (F z)) := by
  have hPhysical := U.regular_piece_products_integrable_of_whole V hac hcd hdb hAC hCD hDB
    P Q hP hQ hs ht hU hV F hI
  obtain ⟨hTarget,hTargetEq⟩ := U'.product_integrable_integral_eq_regular_nine_pieces V'
    hac' hcd' hdb' hAC' hCD' hDB' P Q hP hQ hs ht hU' hV' F hPhysical
  have hSourceEq := (U.product_integrable_integral_eq_regular_nine_pieces V
    hac hcd hdb hAC hCD hDB P Q hP hQ hs ht hU hV F hPhysical).2
  exact ⟨hTarget,hTargetEq.trans hSourceEq.symm⟩

end
end AggarwalHuang
