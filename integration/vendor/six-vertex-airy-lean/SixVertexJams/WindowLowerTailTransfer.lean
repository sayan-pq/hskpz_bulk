import SixVertexJams.StoppedWindow
import SixVertexJams.WindowLowerTail

namespace SixVertexJams.WindowLowerTail

open Set

noncomputable section

namespace Interval

theorem data_start_position {N s : ℕ} (I : Interval N s) (σ : Configuration N) :
    RowBridge.column 0 ((I.block.data (Configuration.pathCoordinatesEquiv N σ)).start 0) + 1 =
      outerPosition σ I.left := by
  simpa only [Fin.val_zero, add_zero] using I.scalarColumns_extract σ 0

theorem data_finish_position {N s : ℕ} (I : Interval N s) (σ : Configuration N) :
    RowBridge.column 0 ((I.block.data (Configuration.pathCoordinatesEquiv N σ)).finish 0) + 1 =
      outerPosition σ I.right := by
  have h := I.scalarColumns_extract σ (Fin.last I.length)
  rw [Fin.val_last, show I.left + I.length = I.right from I.endRow_eq] at h
  exact h

/-- The event at the chosen global row is the event at the corresponding
local time of the conditional scalar law. -/
theorem conditional_below_eq_scalarProbability {N s : ℕ} (I : Interval N s)
    (W : Weights) (σ : Configuration N) (level : ℝ) :
    Gibbs.probabilityOn (I.block.configurationFiberFinset σ) (Configuration.weight W)
      (fun τ => (outerPosition τ s : ℝ) < level) =
    RowBridge.scalarEventProbability W 0 (I.block.data (Configuration.pathCoordinatesEquiv N σ))
      (RowBridge.belowAt I.middle (level - 1)) := by
  classical
  unfold RowBridge.scalarEventProbability
  rw [← I.block.conditional_eq_rowBridge]
  unfold Gibbs.probabilityOn
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro τ _
  have hPos : (RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N τ))
      I.middle : ℝ) + 1 = (outerPosition τ s : ℝ) := by
    exact_mod_cast I.scalarColumns_middle τ
  change (outerPosition τ s : ℝ) < level ↔
    (RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N τ))
      I.middle : ℝ) < level - 1
  rw [← hPos]
  exact lt_sub_iff_add_lt.symm

end Interval

/-- Finite transfer from two affine witness windows to a single target row.
The only added probability is the failure of at least one witness window. -/
theorem exists_twoWindow_singleRow_below (W : Weights) (hW : W.admissible)
    {α β : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ c > 0, ∀ {N s : ℕ} (H : WitnessWindows N s) (a v u K : ℝ),
      v ∈ Icc α β → 0 ≤ u → 0 < K →
      (∀ l ∈ H.left, ∀ r ∈ H.right, 1 / ((r - l : ℕ) : ℝ) ≤ α / 2 ∧ ((r - l : ℕ) : ℝ) ≤ K) →
      probabilityOnConfigurations W (fun σ : Configuration N => (outerPosition σ s : ℝ) < a + v * s - 1 - u) ≤
        probabilityOnConfigurations W (fun σ : Configuration N =>
          (∀ r ∈ H.left, ¬WitnessWindows.witness a v σ r) ∨
          (∀ r ∈ H.right, ¬WitnessWindows.witness a v σ r)) +
        C * Real.exp (-c * min (u ^ 2 / K) u) := by
  classical
  obtain ⟨C, hC, c, hc, hBridge⟩ := RowBridge.exists_belowAt_tail_of_affine_endpoints W hW hα (β := β)
  refine ⟨C, hC, c, hc, ?_⟩
  intro N s H a v u K hv hu hK hLengths
  apply probabilityOnConfigurations_le_twoWindowFailure_add H W a v _ (by positivity)
  intro σ I hScan
  obtain ⟨⟨hl, hWl⟩, ⟨hr, hWr⟩⟩ := H.scan_hits hScan
  obtain ⟨hLong, hLength⟩ := hLengths _ hl _ hr
  have hnR : 0 < (I.length : ℝ) := by exact_mod_cast I.length_pos
  let D := I.block.data (Configuration.pathCoordinatesEquiv N σ)
  have hLeft : (RowBridge.column 0 (D.start 0) : ℝ) + 1 = (outerPosition σ I.left : ℝ) := by
    exact_mod_cast I.data_start_position σ
  have hRight : (RowBridge.column 0 (D.finish 0) : ℝ) + 1 = (outerPosition σ I.right : ℝ) := by
    exact_mod_cast I.data_finish_position σ
  have hRN : (I.left : ℝ) + I.length = I.right := by
    exact_mod_cast (show I.left + I.length = I.right from I.endRow_eq)
  have hSN : (I.left : ℝ) + I.middle.val = s := by
    exact_mod_cast (show I.left + I.middle.val = s from Nat.add_sub_of_le I.left_lt.le)
  unfold WitnessWindows.witness at hWl hWr
  let base := a + v * I.left - 1
  have hStart : base ≤ (RowBridge.column 0 (D.start 0) : ℝ) := by
    unfold base
    linarith
  have hFinish : base + v * I.length ≤ (RowBridge.column 0 (D.finish 0) : ℝ) := by
    have hSum : v * (I.left : ℝ) + v * I.length = v * I.right := by rw [← mul_add, hRN]
    unfold base
    linarith
  have hHeight : a + v * (s : ℝ) - 1 - u - 1 = base + v * I.middle.val - 1 - u := by
    have hSum : v * (I.left : ℝ) + v * I.middle.val = v * s := by rw [← mul_add, hSN]
    unfold base
    linarith
  rw [I.conditional_below_eq_scalarProbability, hHeight]
  refine (hBridge 0 D (I.data_partition_pos W σ) (I.data_upper_absent σ)
    I.length_pos hLong base v hv hStart hFinish I.middle u hu).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
  exact min_le_min (div_le_div_of_nonneg_left (sq_nonneg u) hnR hLength) le_rfl

/-- The finite window-to-row estimate in the `M`, `Q` scaling of Proposition
5.7, with the tangent witness threshold lowered by a quarter of `M * Q`. -/
theorem exists_twoWindow_singleRow_scaled (W : Weights) (hW : W.admissible)
    {α β L U : ℝ} (hα : 0 < α) (hL : 0 < L) (hU : 0 < U) :
    ∃ C > 0, ∃ c > 0, ∀ {N s : ℕ} (H : WitnessWindows N s) (a v M Q : ℝ),
      v ∈ Icc α β → 0 < M → 0 < Q → 8 ≤ M * Q → M ≤ U * Q ^ 2 →
      (∀ l ∈ H.left, ∀ r ∈ H.right,
        1 / ((r - l : ℕ) : ℝ) ≤ α / 2 ∧ ((r - l : ℕ) : ℝ) ≤ L * Real.sqrt M * Q ^ 2) →
      probabilityOnConfigurations W (fun σ : Configuration N =>
        (outerPosition σ s : ℝ) ≤ a + v * s - M * Q) ≤
        probabilityOnConfigurations W (fun σ : Configuration N =>
          (∀ r ∈ H.left, ¬WitnessWindows.witness (a - M * Q / 4) v σ r) ∨
          (∀ r ∈ H.right, ¬WitnessWindows.witness (a - M * Q / 4) v σ r)) +
        C * Real.exp (-c * (M * Real.sqrt M)) := by
  classical
  obtain ⟨C, hC, c, hc, hTransfer⟩ := exists_twoWindow_singleRow_below W hW (β := β) hα
  let e := min ((1 / 2 : ℝ) ^ 2 / L) ((1 / 2 : ℝ) / Real.sqrt U)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  refine ⟨C, hC, c * e, mul_pos hc he, ?_⟩
  intro N s H a v M Q hv hM hQ hMQ hRange hLengths
  let u := 1 / 2 * M * Q
  let K := L * Real.sqrt M * Q ^ 2
  have hu : 0 ≤ u := by positivity
  have hK : 0 < K := by positivity
  refine le_trans ?_ (le_trans (hTransfer H (a - M * Q / 4) v u K hv hu hK hLengths) ?_)
  · unfold probabilityOnConfigurations Gibbs.probabilityOn
    apply div_le_div_of_nonneg_right _ (Configuration.partition_pos N W).le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro σ hσ
      apply Finset.mem_filter.mpr
      obtain ⟨hMem, hLow⟩ := Finset.mem_filter.mp hσ
      refine ⟨hMem, ?_⟩
      unfold u
      linarith
    · exact fun σ _ _ => (Configuration.weight_pos W σ).le
  · apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hExp := bernsteinExponent hM hQ hK (by norm_num : (0 : ℝ) < 1 / 2) hL hU le_rfl
      (show 1 / 2 * M * Q ≤ u from le_rfl) hRange
    calc
      _ ≤ -c * (e * (M * Real.sqrt M)) :=
        mul_le_mul_of_nonpos_left hExp (neg_nonpos.mpr hc.le)
      _ = _ := by ring

end

end SixVertexJams.WindowLowerTail
