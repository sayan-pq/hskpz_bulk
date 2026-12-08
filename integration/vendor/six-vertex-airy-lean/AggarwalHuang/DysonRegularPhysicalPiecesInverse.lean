import AggarwalHuang.DysonRegularPhysicalPieces
import AggarwalHuang.DysonNativeProductSubarcIntegrability
import AggarwalHuang.DysonAffineProductIntegrabilityInverse

/-! # Genuine whole-contour integrability transfers back to regular physical pieces -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.regular_piece_products_integrable_of_whole
    {a c d b A C D B : ℝ} (U : DysonContourArc a b) (V : DysonContourArc A B)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hAC : A < C) (hCD : C < D) (hDB : D < B)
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
    (F : ℂ → ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B)))) :
    ∀ i j,IntegrableOn (dysonNativeProductKernel (P i).2.2 (Q j).2.2 F)
      (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume) := by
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
  intro i j
  let R := orientedAffineDysonContourArc (P i).2.2.path (hP i).1 (hP i).2.1 (P i).1 (P i).2.1
    (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) (hFirst i)
  let W := orientedAffineDysonContourArc (Q j).2.2.path (hQ j).1 (hQ j).2.1 (Q j).1 (Q j).2.1
    (threePieceIntervalLower A C D j) (threePieceIntervalUpper C D B j) (hSecond j)
  have hBounds₁ := threePieceInterval_bounds hac.le hcd.le hdb.le i
  have hBounds₂ := threePieceInterval_bounds hAC.le hCD.le hDB.le j
  have hNative := U.product_integrable_of_subarc_paths V R W hBounds₁.1 hBounds₁.2.1 hBounds₁.2.2
    hBounds₂.1 hBounds₂.2.1 hBounds₂.2.2 (hU i) (hV j) F hI
  have hPhysical := orientedAffineDysonContourArcs_product_integrable_of_native
    (P i).2.2.path (Q j).2.2.path (hP i).1 (hP i).2.1 (hQ j).1 (hQ j).2.1
    (hs i) (hFirst i) (ht j) (hSecond j) F hNative
  have hEq : dysonNativeProductKernel
      (c1DysonContourArc (P i).2.2.path (hP i).1 (hP i).2.1 (P i).1 (P i).2.1)
      (c1DysonContourArc (Q j).2.2.path (hQ j).1 (hQ j).2.1 (Q j).1 (Q j).2.1) F=
      dysonNativeProductKernel (P i).2.2 (Q j).2.2 F := by
    funext p
    dsimp only [dysonNativeProductKernel,c1DysonContourArc]
    rw [(hP i).2.2 p.1,(hQ j).2.2 p.2]
  rwa [hEq] at hPhysical

end
end AggarwalHuang
