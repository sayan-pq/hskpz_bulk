import AggarwalHuang.DysonCappedCombinedCovarianceFormula
import AggarwalHuang.DysonNativeProductSubarcIntegrability

/-! # The genuine mixed radial core is its intrinsic left/core/right matrix -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def dysonRadialThreeBlocks (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (r T : ℝ) (i : Fin 3) :
    DysonContourArc (threePieceIntervalLower (-T) (-r) r i) (threePieceIntervalUpper (-r) r T i) :=
  c1DysonContourArc S hD hDC (threePieceIntervalLower (-T) (-r) r i) (threePieceIntervalUpper (-r) r T i)

theorem DysonCappedCombinedCovarianceData.mixed_radial_core_eq_four_nine {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL ra rb T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (hTa : ra ≤ T) (hTb : rb ≤ T) :
    let P := dysonRadialThreeBlocks S_b hDb hDCb rb T
    let Q := dysonRadialThreeBlocks S_a hDa hDCa ra T
    let K := dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL
    (∀ (e f : Bool) (i j : Fin 3),Integrable (dysonNativeProductKernel
      (if e then (P i).conjugate else P i) (if f then (Q j).conjugate else Q j) K)
      ((threePieceIntervalMeasure (-T) (-rb) rb T i).prod (threePieceIntervalMeasure (-T) (-ra) ra T j))) ∧
    nativeFourReflectedDoubleIntegral (c1DysonContourArc S_b hDb hDCb (-T) T)
      (c1DysonContourArc S_a hDa hDCa (-T) T) K=
      ∑ i : Fin 3×Fin 3,nativeFourReflectedDoubleIntegral (P i.1) (Q i.2) K := by
  intro P Q K
  let U := c1DysonContourArc S_b hDb hDCb (-T) T
  let V := c1DysonContourArc S_a hDa hDCa (-T) T
  have hT0 : 0 ≤ T := hra.trans hTa
  have hTT : -T ≤ T := by linarith only [hT0]
  have hWhole (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) K)
      ((volume.restrict (Ioc (-T) T)).prod (volume.restrict (Ioc (-T) T))) := by
    have hI := C.piece_integrable e f (1:Fin 3) (1:Fin 3)
    change IntegrableOn (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) K)
      (uIcc (-T) T ×ˢ uIcc (-T) T) (volume.prod volume) at hI
    rw [uIcc_of_le hTT] at hI
    simpa only [IntegrableOn,Measure.prod_restrict] using
      hI.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hbL : -T ≤ -rb := neg_le_neg hTb
  have hbM : -rb ≤ rb := by linarith only [hrb]
  have haL : -T ≤ -ra := neg_le_neg hTa
  have haM : -ra ≤ ra := by linarith only [hra]
  have hPathP (e : Bool) (i : Fin 3) : EqOn (if e then (P i).conjugate else P i).path
      (if e then U.conjugate else U).path
      (Icc (threePieceIntervalLower (-T) (-rb) rb i) (threePieceIntervalUpper (-rb) rb T i)) := by
    intro q _
    cases e <;> rfl
  have hPathQ (f : Bool) (j : Fin 3) : EqOn (if f then (Q j).conjugate else Q j).path
      (if f then V.conjugate else V).path
      (Icc (threePieceIntervalLower (-T) (-ra) ra j) (threePieceIntervalUpper (-ra) ra T j)) := by
    intro q _
    cases f <;> rfl
  have hCells (e f : Bool) (i j : Fin 3) : Integrable (dysonNativeProductKernel
      (if e then (P i).conjugate else P i) (if f then (Q j).conjugate else Q j) K)
      ((threePieceIntervalMeasure (-T) (-rb) rb T i).prod (threePieceIntervalMeasure (-T) (-ra) ra T j)) := by
    have hi := threePieceInterval_bounds hbL hbM hTb i
    have hj := threePieceInterval_bounds haL haM hTa j
    exact (if e then U.conjugate else U).product_integrable_of_subarc_paths
      (if f then V.conjugate else V) (if e then (P i).conjugate else P i) (if f then (Q j).conjugate else Q j)
      hi.1 hi.2.1 hi.2.2 hj.1 hj.2.1 hj.2.2 (hPathP e i) (hPathQ f j) K (hWhole e f)
  have hNine (e f : Bool) := (if e then U.conjugate else U).product_integrable_integral_eq_nine_pieces
    (if f then V.conjugate else V) hbL hbM hTb haL haM hTa
    (fun i => if e then (P i).conjugate else P i) (fun j => if f then (Q j).conjugate else Q j)
    (hPathP e) (hPathQ f) K (hCells e f)
  refine ⟨hCells,?_⟩
  have h00 := (hNine false false).2.1
  have h01 := (hNine false true).2.1
  have h10 := (hNine true false).2.1
  have h11 := (hNine true true).2.1
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  change nativeFourReflectedDoubleIntegral U V K=_
  unfold nativeFourReflectedDoubleIntegral
  rw [h00,h01,h10,h11]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]

end
end AggarwalHuang
