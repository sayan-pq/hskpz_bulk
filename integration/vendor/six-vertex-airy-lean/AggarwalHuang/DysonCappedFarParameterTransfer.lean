import AggarwalHuang.DysonCappedFarThreeBlockIntegral
import AggarwalHuang.DysonSamePhysicalPiecesTransfer

/-! # The retained far/core/far contours transfer to the actual enclosing parametrization -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

theorem DysonCappedFarFullArcData.affine_physical_piece_paths
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    {GA GB : VerticalGraph} {r T : ℝ} (C : DysonRealCappedFarArcPair S GA GB r T)
    (D : DysonCappedFarFullArcData S hS hSD C) (hT : 0 < T) (e : Bool) :
    let P := dysonCappedPhysicalPieces S hS hSD (-T) T (S (-T)) (S T)
    ∀ i : Fin 3,EqOn (fun q => (if e then (P i).2.2.conjugate else (P i).2.2).path
      (affineIntervalParameter (P i).1 (P i).2.1
        (threePieceIntervalLower (-T-1) (-T) T i) (threePieceIntervalUpper (-T) T (T+1) i) q))
      (if e then D.arc.conjugate else D.arc).path
      (Icc (threePieceIntervalLower (-T-1) (-T) T i) (threePieceIntervalUpper (-T) T (T+1) i)) := by
  intro P
  have hBase (i : Fin 3) : EqOn (fun q => (P i).2.2.path
      (affineIntervalParameter (P i).1 (P i).2.1
        (threePieceIntervalLower (-T-1) (-T) T i) (threePieceIntervalUpper (-T) T (T+1) i) q))
      D.arc.path
      (Icc (threePieceIntervalLower (-T-1) (-T) T i) (threePieceIntervalUpper (-T) T (T+1) i)) := by
    fin_cases i
    · intro q hq
      exact (D.left_cap q hq).symm
    · intro q hq
      change S (affineIntervalParameter (-T) T (-T) T q)=D.arc.path q
      have hAff : affineIntervalParameter (-T) T (-T) T q=q := by
        unfold affineIntervalParameter
        field_simp [hT.ne']
        ring
      rw [hAff]
      exact (D.radial q hq).symm
    · intro q hq
      exact (D.right_cap q hq).symm
  cases e
  · exact hBase
  · intro i q hq
    change star ((P i).2.2.path (affineIntervalParameter (P i).1 (P i).2.1
      (threePieceIntervalLower (-T-1) (-T) T i) (threePieceIntervalUpper (-T) T (T+1) i) q))=star (D.arc.path q)
    exact congrArg star (hBase i hq)

theorem cappedFar_product_transfer_to_actual_capped_arcs
    {a c d b A C D B : ℝ} (U : DysonContourArc a b) (V : DysonContourArc A B)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hAC : A < C) (hCD : C < D) (hDB : D < B)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    {GA GB : VerticalGraph} {r₁ r₂ T : ℝ} (hT : 0 < T)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T) (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (D₁ : DysonCappedFarFullArcData S₁ hS₁ hSD₁ C₁) (D₂ : DysonCappedFarFullArcData S₂ hS₂ hSD₂ C₂)
    (e f : Bool) :
    let P := dysonCappedPhysicalPieces S₂ hS₂ hSD₂ (-T) T (S₂ (-T)) (S₂ T)
    let Q := dysonCappedPhysicalPieces S₁ hS₁ hSD₁ (-T) T (S₁ (-T)) (S₁ T)
    ∀ (_hU : ∀ i,EqOn (fun q => (if e then (P i).2.2.conjugate else (P i).2.2).path
      (affineIntervalParameter (P i).1 (P i).2.1
        (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) q)) U.path
      (Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)))
      (_hV : ∀ i,EqOn (fun q => (if f then (Q i).2.2.conjugate else (Q i).2.2).path
      (affineIntervalParameter (Q i).1 (Q i).2.1
        (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) q)) V.path
      (Icc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i)))
      (K : ℂ → ℂ → ℂ)
      (_hI : Integrable (dysonNativeProductKernel (if e then D₂.arc.conjugate else D₂.arc)
        (if f then D₁.arc.conjugate else D₁.arc) K)
        ((volume.restrict (Ioc (-T-1) (T+1))).prod (volume.restrict (Ioc (-T-1) (T+1))))),
      Integrable (dysonNativeProductKernel U V K)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      U.integral (fun z => V.integral (K z))=
        (if e then D₂.arc.conjugate else D₂.arc).integral
          (fun z => (if f then D₁.arc.conjugate else D₁.arc).integral (K z)) := by
  intro P Q hU hV K hI
  let R (i : Fin 3) : Σ l : ℝ,Σ r : ℝ,DysonContourArc l r :=
    ⟨(P i).1,(P i).2.1,if e then (P i).2.2.conjugate else (P i).2.2⟩
  let W (i : Fin 3) : Σ l : ℝ,Σ r : ℝ,DysonContourArc l r :=
    ⟨(Q i).1,(Q i).2.1,if f then (Q i).2.2.conjugate else (Q i).2.2⟩
  have hR (i : Fin 3) : Differentiable ℝ (R i).2.2.path ∧ Continuous (deriv (R i).2.2.path) ∧
      ∀ q,deriv (R i).2.2.path q=(R i).2.2.velocity q :=
    dysonCappedPhysicalPieces_path_regular S₂ hS₂ hSD₂ (-T) T (S₂ (-T)) (S₂ T) e i
  have hW (i : Fin 3) : Differentiable ℝ (W i).2.2.path ∧ Continuous (deriv (W i).2.2.path) ∧
      ∀ q,deriv (W i).2.2.path q=(W i).2.2.velocity q :=
    dysonCappedPhysicalPieces_path_regular S₁ hS₁ hSD₁ (-T) T (S₁ (-T)) (S₁ T) f i
  have hRNe (i : Fin 3) : (R i).1 ≠ (R i).2.1 := by
    fin_cases i
    · exact (hUpper₂ (-T)).ne
    · change -T ≠ T
      linarith only [hT]
    · exact (hUpper₂ T).ne'
  have hWNe (i : Fin 3) : (W i).1 ≠ (W i).2.1 := by
    fin_cases i
    · exact (hUpper₁ (-T)).ne
    · change -T ≠ T
      linarith only [hT]
    · exact (hUpper₁ T).ne'
  exact (if e then D₂.arc.conjugate else D₂.arc).product_transfer_of_same_regular_pieces
    (if f then D₁.arc.conjugate else D₁.arc) U V
    (by linarith : -T-1 < -T) (by linarith only [hT] : -T < T) (by linarith : T < T+1)
    (by linarith : -T-1 < -T) (by linarith only [hT] : -T < T) (by linarith : T < T+1)
    hac hcd hdb hAC hCD hDB R W hR hW hRNe hWNe
    (D₂.affine_physical_piece_paths S₂ hS₂ hSD₂ C₂ hT e)
    (D₁.affine_physical_piece_paths S₁ hS₁ hSD₁ C₁ hT f) hU hV K hI

end
end AggarwalHuang
