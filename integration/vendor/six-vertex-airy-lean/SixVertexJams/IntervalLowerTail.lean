import SixVertexJams.WindowLowerTailTransfer

namespace SixVertexJams.WindowLowerTail

open Set

noncomputable section

/-- A lattice point of a path segment is below a given affine profile. -/
def intervalBelowLine {N : ℕ} (l r : ℕ) (a v : ℝ) (σ : Configuration N) : Prop :=
  ∃ s ∈ Finset.Icc l r, (outerPosition σ s : ℝ) < a + v * s

namespace Interval

theorem conditional_belowLine_eq_scalarProbability {N s : ℕ} (I : Interval N s)
    (W : Weights) (σ : Configuration N) (a v u : ℝ) :
    (by
      classical
      exact Gibbs.probabilityOn (I.block.configurationFiberFinset σ) (Configuration.weight W)
        (intervalBelowLine I.left I.right (a - 1 - u) v)) =
    RowBridge.scalarEventProbability W 0 (I.block.data (Configuration.pathCoordinatesEquiv N σ))
      (RowBridge.lowerTailEvent v (a + v * I.left - 1) (1 + u)) := by
  classical
  unfold RowBridge.scalarEventProbability
  rw [← I.block.conditional_eq_rowBridge]
  unfold Gibbs.probabilityOn
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro τ _
  constructor
  · rintro ⟨r, hr, hLow⟩
    obtain ⟨hLeft, hRight⟩ := Finset.mem_Icc.mp hr
    let t : Fin (I.length + 1) := ⟨r - I.left, by unfold Interval.length; omega⟩
    have hRow : I.left + t.val = r := Nat.add_sub_of_le hLeft
    have hScalar := I.scalarColumns_extract τ t
    rw [hRow] at hScalar
    have hp : (RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N τ)) t : ℝ) + 1 =
      (outerPosition τ r : ℝ) := by exact_mod_cast hScalar
    have hh : (I.left : ℝ) + t.val = r := by exact_mod_cast hRow
    have hV : v * I.left + v * t.val = v * r := by rw [← mul_add, hh]
    refine ⟨t, ?_⟩
    change (outerPosition τ r : ℝ) < a - 1 - u + v * r at hLow
    linarith only [hLow, hp, hV]
  · rintro ⟨t, hLow⟩
    let r := I.left + t.val
    have hr : r ∈ Finset.Icc I.left I.right := by
      have h := t.isLt
      have hEnd : I.left + I.length = I.right := I.endRow_eq
      apply Finset.mem_Icc.mpr
      constructor <;> dsimp only [r] <;> omega
    have hp : (RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N τ)) t : ℝ) + 1 =
      (outerPosition τ r : ℝ) := by exact_mod_cast I.scalarColumns_extract τ t
    have hh : (I.left : ℝ) + t.val = r := by simp [r]
    have hV : v * I.left + v * t.val = v * r := by rw [← mul_add, hh]
    refine ⟨r, hr, ?_⟩
    change (RowBridge.scalarColumns 0 (I.block.extract (Configuration.pathCoordinatesEquiv N τ)) t : ℝ) -
      v * t.val < a + v * I.left - 1 - (1 + u) at hLow
    linarith only [hLow, hp, hV]

end Interval

/-- If both endpoints are above a line, the whole interval is unlikely to be
far below that line. The finite Gibbs law is averaged over the actual
configuration fibers. -/
theorem exists_intervalBelowLine_tail_of_endpoints (W : Weights) (hW : W.admissible)
    {α β : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ c > 0, ∀ {N : ℕ} (l r : ℕ) (a v u : ℝ),
      0 < l → l + 1 < r → r ≤ N → 0 ≤ u → v ∈ Icc α β →
      1 / ((r - l : ℕ) : ℝ) ≤ α / 2 →
      probabilityOnConfigurations W (intervalBelowLine (N := N) l r (a - 1 - u) v) ≤
        probabilityOnConfigurations W (fun σ : Configuration N =>
          (outerPosition σ l : ℝ) < a + v * l ∨ (outerPosition σ r : ℝ) < a + v * r) +
        C * Real.exp (-c * min (u ^ 2 / ((r - l : ℕ) : ℝ)) u) := by
  classical
  obtain ⟨C, hC, c, hc, hB⟩ := RowBridge.exists_belowLine_tail_of_affine_endpoints W hW hα (β := β)
  refine ⟨C, hC, c, hc, ?_⟩
  intro N l r a v u hl hlt hr hu hv hLong
  let H : WitnessWindows N (l + 1) :=
    ⟨{l}, {r}, fun x hs => by
      have hx : x = l := Finset.mem_singleton.mp hs
      rw [hx]
      exact ⟨hl, Nat.lt_succ_self l⟩,
      fun x hs => by
        have hx : x = r := Finset.mem_singleton.mp hs
        rw [hx]
        exact ⟨hlt, hr⟩⟩
  let E := intervalBelowLine (N := N) l r (a - 1 - u) v
  let K := C * Real.exp (-c * min (u ^ 2 / ((r - l : ℕ) : ℝ)) u)
  have hBad : (fun σ : Configuration N => (∀ t ∈ H.left, ¬WitnessWindows.witness a v σ t) ∨
      (∀ t ∈ H.right, ¬WitnessWindows.witness a v σ t)) =
      (fun σ : Configuration N => (outerPosition σ l : ℝ) < a + v * l ∨ (outerPosition σ r : ℝ) < a + v * r) := by
    funext σ
    simp only [H, Finset.mem_singleton, forall_eq, WitnessWindows.witness, not_le]
  have hLocal : ∀ σ I, H.scan a v σ = some I →
      @Gibbs.probabilityOn _ (I.block.configurationFiberFinset σ) (Configuration.weight W)
        E (Classical.decPred E) ≤ K := by
    intro σ I hScan
    obtain ⟨⟨hL, hgL⟩, ⟨hR, hgR⟩⟩ := H.scan_hits hScan
    have hL' : I.left = l := Finset.mem_singleton.mp hL
    have hR' : I.right = r := Finset.mem_singleton.mp hR
    have hN : I.length = r - l := by rw [Interval.length, hL', hR']
    let D := I.block.data (Configuration.pathCoordinatesEquiv N σ)
    let base := a + v * I.left - 1
    have hPosL : (RowBridge.column 0 (D.start 0) : ℝ) + 1 = (outerPosition σ I.left : ℝ) := by
      exact_mod_cast I.data_start_position σ
    have hPosR : (RowBridge.column 0 (D.finish 0) : ℝ) + 1 = (outerPosition σ I.right : ℝ) := by
      exact_mod_cast I.data_finish_position σ
    have hStart : base ≤ (RowBridge.column 0 (D.start 0) : ℝ) := by
      have hg : a + v * I.left ≤ (outerPosition σ I.left : ℝ) := hgL
      unfold base
      linarith only [hPosL, hg]
    have hFinish : base + v * I.length ≤ (RowBridge.column 0 (D.finish 0) : ℝ) := by
      have hg : a + v * I.right ≤ (outerPosition σ I.right : ℝ) := hgR
      have hRow : (I.left : ℝ) + I.length = I.right := by
        exact_mod_cast (show I.left + I.length = I.right from I.endRow_eq)
      have hMul : v * I.left + v * I.length = v * I.right := by rw [← mul_add, hRow]
      unfold base
      linarith only [hPosR, hg, hMul]
    have hBound := hB 0 D (I.data_partition_pos W σ) (I.data_upper_absent σ) I.length_pos
      (by rw [hN]; exact hLong) base v hv hStart hFinish u hu
    rw [show E = intervalBelowLine (N := N) I.left I.right (a - 1 - u) v by rw [hL', hR']]
    rw [I.conditional_belowLine_eq_scalarProbability]
    refine hBound.trans_eq ?_
    unfold K
    rw [hN]
  have h := probabilityOnConfigurations_le_twoWindowFailure_add H W a v E (K := K)
    (by positivity) hLocal
  rwa [hBad] at h

end

end SixVertexJams.WindowLowerTail
