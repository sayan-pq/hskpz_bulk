import AggarwalHuang.DysonCappedCombinedCovarianceFormula
import AggarwalHuang.DysonCappedFarParameterTransfer

/-! # The actual mixed covariance is exactly the capped far/core/far matrix

Every block inherits genuine joint integrability from the already constructed
source covariance data. The far blocks are the actual real-ended arcs used in
the LEFT and RIGHT branch-correction identities.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3400000

theorem DysonCappedCombinedCovarianceData.enclosing_combined_eq_capped_far_four_nine {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL ra rb T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (Ca : DysonRealCappedFarArcPair S_a GB GA ra T) (Cb : DysonRealCappedFarArcPair S_b GA GB rb T)
    (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (hTa : ra < T) (hTb : rb < T)
    (hUb : ∀ r,0 < (S_b r).im) (hUa : ∀ r,0 < (S_a r).im) :
    let P := dysonCappedFarThreeBlocks S_b hDb hDCb Cb
    let Q := dysonCappedFarThreeBlocks S_a hDa hDCa Ca
    let K := dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL
    (∀ (e f : Bool) (i j : Fin 3),Integrable (dysonNativeProductKernel
      (if e then (P i).conjugate else P i) (if f then (Q j).conjugate else Q j) K)
      ((threePieceIntervalMeasure (-T-1) (-rb) rb (T+1) i).prod
        (threePieceIntervalMeasure (-T-1) (-ra) ra (T+1) j))) ∧
    C.first.integral (fun z => C.second.integral (K z))=
      ∑ i : Fin 3×Fin 3,nativeFourReflectedDoubleIntegral (P i.1) (Q i.2) K := by
  intro P Q K
  have hT : 0 < T := hra.trans_lt hTa
  obtain ⟨Da⟩ := exists_dysonCappedFarFullArcData S_a hDa hDCa Ca hra hTa
  obtain ⟨Db⟩ := exists_dysonCappedFarFullArcData S_b hDb hDCb Cb hrb hTb
  have hWhole (e f : Bool) := dyson_capped_native_integral_eq_nine_physical_pieces
    (if e then Db.arc.conjugate else Db.arc) (if f then Da.arc.conjugate else Da.arc)
    (by linarith : -T-1 < -T) (by linarith only [hT] : -T < T) (by linarith : T < T+1)
    (by linarith : -T-1 < -T) (by linarith only [hT] : -T < T) (by linarith : T < T+1)
    S_b S_a hDb hDCb hDa hDCa (by linarith only [hT]) (by linarith only [hT])
    (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) (hUb _) (hUb _) (hUa _) (hUa _) e f
    (Db.affine_physical_piece_paths S_b hDb hDCb Cb hT e)
    (Da.affine_physical_piece_paths S_a hDa hDCa Ca hT f) K (C.piece_integrable e f)
  have hbL : -T-1 ≤ -rb := by linarith only [hTb]
  have hbM : -rb ≤ rb := by linarith only [hrb]
  have hbR : rb ≤ T+1 := by linarith only [hTb]
  have haL : -T-1 ≤ -ra := by linarith only [hTa]
  have haM : -ra ≤ ra := by linarith only [hra]
  have haR : ra ≤ T+1 := by linarith only [hTa]
  have hPathP (e : Bool) (i : Fin 3) : EqOn (if e then (P i).conjugate else P i).path
      (if e then Db.arc.conjugate else Db.arc).path
      (Icc (threePieceIntervalLower (-T-1) (-rb) rb i) (threePieceIntervalUpper (-rb) rb (T+1) i)) := by
    cases e
    · exact Db.block_path i
    · intro q hq
      exact congrArg conj (Db.block_path i hq)
  have hPathQ (f : Bool) (j : Fin 3) : EqOn (if f then (Q j).conjugate else Q j).path
      (if f then Da.arc.conjugate else Da.arc).path
      (Icc (threePieceIntervalLower (-T-1) (-ra) ra j) (threePieceIntervalUpper (-ra) ra (T+1) j)) := by
    cases f
    · exact Da.block_path j
    · intro q hq
      exact congrArg conj (Da.block_path j hq)
  have hCells (e f : Bool) (i j : Fin 3) : Integrable (dysonNativeProductKernel
      (if e then (P i).conjugate else P i) (if f then (Q j).conjugate else Q j) K)
      ((threePieceIntervalMeasure (-T-1) (-rb) rb (T+1) i).prod
        (threePieceIntervalMeasure (-T-1) (-ra) ra (T+1) j)) := by
    have hi := threePieceInterval_bounds hbL hbM hbR i
    have hj := threePieceInterval_bounds haL haM haR j
    exact (if e then Db.arc.conjugate else Db.arc).product_integrable_of_subarc_paths
      (if f then Da.arc.conjugate else Da.arc) (if e then (P i).conjugate else P i) (if f then (Q j).conjugate else Q j)
      hi.1 hi.2.1 hi.2.2 hj.1 hj.2.1 hj.2.2 (hPathP e i) (hPathQ f j) K (hWhole e f).1
  have hNine (e f : Bool) := (if e then Db.arc.conjugate else Db.arc).product_integrable_integral_eq_nine_pieces
    (if f then Da.arc.conjugate else Da.arc) hbL hbM hbR haL haM haR
    (fun i => if e then (P i).conjugate else P i) (fun j => if f then (Q j).conjugate else Q j)
    (hPathP e) (hPathQ f) K (hCells e f)
  have hTrans (e f : Bool) :
      (if e then C.first.upper.conjugate else C.first.upper).integral (fun z =>
        (if f then C.second.upper.conjugate else C.second.upper).integral (K z))=
      ∑ i : Fin 3×Fin 3,(if e then (P i.1).conjugate else P i.1).integral (fun z =>
        (if f then (Q i.2).conjugate else Q i.2).integral (K z)) := by
    exact (C.integral_nine e f).trans ((hWhole e f).2.symm.trans (hNine e f).2.1)
  refine ⟨hCells,?_⟩
  have hFirst := (C.first_nodes 0).1.trans (C.first_nodes 0).2
  have hSecond := (C.second_nodes 0).1.trans (C.second_nodes 0).2
  rw [C.first.integral_integral_eq_four_reflected_of_product_integrable C.second hFirst.le hSecond.le
    C.first_reflection C.second_reflection K C.product_integrable]
  have h00 := hTrans false false
  have h01 := hTrans false true
  have h10 := hTrans true false
  have h11 := hTrans true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00,h01,h10,h11]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]

end
end AggarwalHuang
