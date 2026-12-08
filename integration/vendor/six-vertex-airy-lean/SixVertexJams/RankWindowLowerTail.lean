import SixVertexJams.RankStopping
import SixVertexJams.ScalarWallTail

namespace SixVertexJams.WindowLowerTail

open Set

noncomputable section

/-- On a set of rows, the curve above the resampled rank stays above the
reference line. Rank zero has no upper constraint. -/
def rankUpperGood {N : ℕ} (j : ℕ) (span : Finset ℕ) (a v : ℝ) (σ : Configuration N) : Prop :=
  0 < j → ∀ r ∈ span, a + v * r ≤ (rankPosition σ (j - 1) r : ℝ)

namespace RankInterval

theorem otherRankPosition_eq_of_exterior {N j s : ℕ} (I : RankInterval N j s)
    {σ τ : Configuration N} (h : I.block.configurationExterior σ = I.block.configurationExterior τ)
    {k r : ℕ} (hk : k ≠ j) : rankPosition σ k r = rankPosition τ k r := by
  by_cases hr : k < r ∧ r ≤ N
  · rw [rankPosition, dif_pos hr, rankPosition, dif_pos hr]
    have h' := I.block.coordinate_eq_of_exterior h hr.2 hr.1 (by
      change ¬ (j ≤ k ∧ k ≤ j + 0 ∧ I.left < r ∧ r < I.left + I.length)
      omega)
    rw [h']
  · simp [rankPosition, hr]

theorem start_position {N j s : ℕ} (I : RankInterval N j s) (σ : Configuration N) :
    RowBridge.column 0 ((I.block.data (Configuration.pathCoordinatesEquiv N σ)).start 0) + 1 =
      rankPosition σ j I.left := by
  have h := I.scalarColumns_extract σ (0 : Fin (I.length + 1))
  simpa only [RowBridge.scalarColumns, Resampling.Block.data, Fin.val_zero, Nat.add_zero] using h

theorem finish_position {N j s : ℕ} (I : RankInterval N j s) (σ : Configuration N) :
    RowBridge.column 0 ((I.block.data (Configuration.pathCoordinatesEquiv N σ)).finish 0) + 1 =
      rankPosition σ j I.right := by
  have h := I.scalarColumns_extract σ (Fin.last I.length)
  have hEnd : I.left + I.length = I.right := I.endRow_eq
  simpa only [RowBridge.scalarColumns, Resampling.Block.data, Fin.val_last, hEnd] using h

private theorem upper_height_eq {N j s : ℕ} (I : RankInterval N j s) (σ : Configuration N)
    (t : Fin (I.length + 1)) (hj : 0 < j) :
    (I.block.data (Configuration.pathCoordinatesEquiv N σ)).upper.height t + 1 =
      rankPosition σ (j - 1) (I.left + t.val) := by
  have hr : j - 1 < I.left + t.val ∧ I.left + t.val ≤ N :=
    ⟨by have := I.rank_lt_left; omega, I.block.absRow_le t⟩
  unfold rankPosition
  rw [dif_pos hr]
  simp only [Resampling.Block.data, Resampling.Block.upperColumn, Resampling.Block.absRow, block, hj, dite_true]

/-- The upper reference line remains valid at all staggered predecessors. -/
theorem lowerTailReference_of_rank_witnesses {N j s : ℕ} (I : RankInterval N j s)
    (σ : Configuration N) (a v : ℝ)
    (hL : a + v * I.left ≤ (rankPosition σ j I.left : ℝ))
    (hR : a + v * I.right ≤ (rankPosition σ j I.right : ℝ))
    (hU : ∀ t : Fin (I.length + 1), 0 < j →
      a + v * (I.left + t.val : ℕ) ≤ (rankPosition σ (j - 1) (I.left + t.val) : ℝ)) :
    RowBridge.LowerTailReference 0 (I.block.data (Configuration.pathCoordinatesEquiv N σ))
      v (a + v * I.left - 1) := by
  let D := I.block.data (Configuration.pathCoordinatesEquiv N σ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (RowBridge.column 0 (D.start 0) : ℝ) + 1 = (rankPosition σ j I.left : ℝ) := by
      exact_mod_cast I.start_position σ
    linarith only [hL, h]
  · have h : (RowBridge.column 0 (D.finish 0) : ℝ) + 1 = (rankPosition σ j I.right : ℝ) := by
      exact_mod_cast I.finish_position σ
    have hRow : (I.left : ℝ) + (I.length : ℝ) = (I.right : ℝ) := by exact_mod_cast I.endRow_eq
    have hMul : v * (I.left : ℝ) + v * (I.length : ℝ) = v * (I.right : ℝ) := by rw [← mul_add, hRow]
    linarith only [hR, h, hMul]
  · intro t y ht
    by_cases hj : 0 < j
    · have he : D.upper.orderAt t = some (D.upper.height t) := by
        simp [D, Resampling.Block.data, block, RowBridge.Wall.orderAt, hj]
      rw [he] at ht
      have hEq := Option.some.inj ht
      have h : (D.upper.height t : ℝ) + 1 = (rankPosition σ (j - 1) (I.left + t.val) : ℝ) := by
        exact_mod_cast I.upper_height_eq σ t hj
      have hh := hU t hj
      push_cast at hh
      rw [← hEq]
      linarith only [h, hh, mul_add v (I.left : ℝ) (t.val : ℝ)]
    · simp [Resampling.Block.data, block, RowBridge.Wall.orderAt, hj] at ht
  · intro t y ht
    by_cases hj : 0 < j
    · have he : D.upper.upperContactAt t = some (D.upper.height t.castSucc) := by
        simp [D, Resampling.Block.data, block, RowBridge.Wall.upperContactAt, hj]
      rw [he] at ht
      have hEq := Option.some.inj ht
      have h : (D.upper.height t.castSucc : ℝ) + 1 =
          (rankPosition σ (j - 1) (I.left + t.val) : ℝ) := by
        exact_mod_cast I.upper_height_eq σ t.castSucc hj
      have hh := hU t.castSucc hj
      simp only [Fin.coe_castSucc, Nat.cast_add] at hh
      rw [← hEq]
      linarith only [h, hh, mul_add v (I.left : ℝ) (t.val : ℝ)]
    · simp [Resampling.Block.data, block, RowBridge.Wall.upperContactAt, hj] at ht

end RankInterval

set_option maxHeartbeats 1300000 in
/-- After successful inward scans, the curve stays above the witness line
on the central interval with the corrected scalar-bridge lower tail. -/
theorem exists_rankWindow_lowerTail (W : Weights) (hW : W.admissible) {S : Set ℝ}
    (hS : IsCompact S) (hPos : S ⊆ Ioi 0) :
    ∃ C > 0, ∃ c > 0, ∀ {N j s : ℕ} (H : RankWitnessWindows N j s)
      (span center : Finset ℕ) {L a v u : ℝ},
      0 < L → v ∈ S → 0 ≤ u →
      (∀ l ∈ H.left, ∀ r ∈ H.right, (r - l : ℕ) ≤ L) →
      (∀ l ∈ H.left, ∀ r ∈ H.right, Finset.Icc l r ⊆ span) →
      (∀ l ∈ H.left, ∀ r ∈ H.right, center ⊆ Finset.Icc l r) →
      probabilityOnConfigurations W (fun σ : Configuration N =>
        ∃ t ∈ center, (rankPosition σ j t : ℝ) < a + v * t - u) ≤
      probabilityOnConfigurations W (fun σ : Configuration N =>
        (∀ r ∈ H.left, ¬RankWitnessWindows.witness j a v σ r) ∨
        (∀ r ∈ H.right, ¬RankWitnessWindows.witness j a v σ r)) +
      probabilityOnConfigurations W (fun σ : Configuration N => ¬ rankUpperGood j span a v σ) +
      C * Real.exp (-c * min (u ^ 2 / L) u) := by
  classical
  obtain ⟨C, hC, c, hc, hTail⟩ := RowBridge.exists_corrected_scalarWall_tail W hW hS hPos
  refine ⟨C, hC, c, hc, ?_⟩
  intro N j s H span center L a v u hL hv hu hLength hSpan hCenter
  let bad (σ : Configuration N) := ∃ t ∈ center, (rankPosition σ j t : ℝ) < a + v * t - u
  let good (σ : Configuration N) := rankUpperGood j span a v σ
  let E (σ : Configuration N) := bad σ ∧ good σ
  letI : DecidablePred E := Classical.decPred E
  let K := C * Real.exp (-c * min (u ^ 2 / L) u)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLocal (σ : Configuration N) (I : RankInterval N j s) (h : H.scan a v σ = some I) :
      @Gibbs.probabilityOn _ (I.block.configurationFiberFinset σ) (Configuration.weight W) E
        (Classical.decPred E) ≤ K := by
    obtain ⟨⟨hIL, hWL⟩, ⟨hIR, hWR⟩⟩ := H.scan_hits h
    by_cases hg : good σ
    · let D := I.block.data (Configuration.pathCoordinatesEquiv N σ)
      let base := a + v * I.left - 1
      have hRef : RowBridge.LowerTailReference 0 D v base := by
        apply I.lowerTailReference_of_rank_witnesses σ a v hWL hWR
        intro t hj
        apply hg hj
        apply hSpan I.left hIL I.right hIR
        apply Finset.mem_Icc.mpr
        have hEnd : I.left + I.length = I.right := I.endRow_eq
        have ht := t.isLt
        omega
      let A := RowBridge.lowerTailEvent (n := I.length) v base u
      let ev (x : RowBridge.Array 0 I.length N) := RowBridge.scalarColumns 0 x ∈ A
      have hTo (τ : Configuration N) (hEv : E τ) :
          ev (I.block.extract (Configuration.pathCoordinatesEquiv N τ)) := by
        obtain ⟨r, hr, hbad⟩ := hEv.1
        have hBetween := Finset.mem_Icc.mp (hCenter I.left hIL I.right hIR hr)
        let t : Fin (I.length + 1) := ⟨r - I.left, by unfold RankInterval.length; omega⟩
        have hRow : I.left + t.val = r := Nat.add_sub_of_le hBetween.1
        have he : (I.left : ℝ) + t.val = r := by exact_mod_cast hRow
        have hCol : (RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N τ)) t : ℝ) + 1 =
            (rankPosition τ j r : ℝ) := by
          exact_mod_cast (hRow ▸ I.scalarColumns_extract τ t)
        have hMul : v * (I.left : ℝ) + v * (t.val : ℝ) = v * (r : ℝ) := by rw [← mul_add, he]
        refine ⟨t, ?_⟩
        change (RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N τ)) t : ℝ) -
          v * t.val < a + v * I.left - 1 - u
        linarith only [hbad, hCol, hMul]
      have hTo' : @Gibbs.probabilityOn _ (I.block.configurationFiberFinset σ) (Configuration.weight W) E
          (Classical.decPred E) ≤ RowBridge.scalarEventProbability W 0 D A := by
        unfold RowBridge.scalarEventProbability
        rw [← I.block.conditional_eq_rowBridge W σ ev]
        unfold Gibbs.probabilityOn
        apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg (fun x _ => (Configuration.weight_pos W x).le))
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h).1, hTo _ (Finset.mem_filter.mp h).2⟩)
          (fun x _ _ => (Configuration.weight_pos W x).le)
      have hTail' := hTail 0 D (I.data_partition_pos W σ) I.length_pos hv hu
        (RowBridge.upperTailReferenceHeight_is_reference 0 D v) hRef
      have hNonneg : 0 ≤ RowBridge.scalarEventProbability W 0 D
          (RowBridge.upperTailEvent v (RowBridge.upperTailReferenceHeight 0 D v) u) := by
        unfold RowBridge.scalarEventProbability RowBridge.eventProbability
        exact div_nonneg (Finset.sum_nonneg (fun x _ => RowBridge.weight_nonneg W 0 D x))
          (RowBridge.partition_nonneg W 0 D)
      have hN : (I.length : ℝ) ≤ L := hLength I.left hIL I.right hIR
      have hN₀ : 0 < (I.length : ℝ) := by exact_mod_cast I.length_pos
      have hExp := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left
          (min_le_min_right u (div_le_div_of_nonneg_left (sq_nonneg u) hN₀ hN)) (neg_nonpos.mpr hc.le))
      exact hTo'.trans ((le_add_of_nonneg_left hNonneg).trans
        (hTail'.trans (mul_le_mul_of_nonneg_left hExp hC.le)))
    · have hEmpty : (I.block.configurationFiberFinset σ).filter E = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro τ ht
        have hExt := (I.block.mem_configurationFiberFinset σ τ).mp (Finset.mem_filter.mp ht).1
        have hGood := (Finset.mem_filter.mp ht).2.2
        apply hg
        intro hj t ht
        have hEq := I.otherRankPosition_eq_of_exterior hExt.symm (r := t) (by omega : j - 1 ≠ j)
        rw [hEq]
        exact hGood hj t ht
      unfold Gibbs.probabilityOn
      rw [hEmpty, Finset.sum_empty, zero_div]
      exact hK
  have hSuccess := probabilityOnConfigurations_le_rankWindowFailure_add H W a v E hK hLocal
  have hAll : ∀ σ : Configuration N, bad σ → E σ ∨ ¬good σ := by
    intro σ h
    by_cases hg : good σ
    · exact Or.inl ⟨h, hg⟩
    · exact Or.inr hg
  have hSplit := (probabilityOnConfigurations_mono W hAll).trans (probabilityOnConfigurations_or_le W E (fun σ => ¬good σ))
  linarith only [hSuccess, hSplit]

end

end SixVertexJams.WindowLowerTail
