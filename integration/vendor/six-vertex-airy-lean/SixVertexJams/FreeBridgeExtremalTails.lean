import SixVertexJams.FreeParallelBridges
import SixVertexJams.GibbsProbabilityComplement

namespace SixVertexJams.RowBridge

open Set

noncomputable section

def chordSlope {m n B : ℕ} (D : Data m n B) (j : Fin (m + 1)) : ℝ :=
  (((D.finish j).val - (D.start j).val : ℕ) : ℝ) / n

def topAboveChord {m n B : ℕ} (o : ℤ) (D : Data m n B) (y : ℝ) (x : Array m n B) : Prop :=
  ∃ t : Fin (n + 1), y <
    (column o (x (0, t)) : ℝ) - (column o (D.start 0) : ℝ) - chordSlope D 0 * t.val

def bottomBelowChord {m n B : ℕ} (o : ℤ) (D : Data m n B) (y : ℝ) (x : Array m n B) : Prop :=
  ∃ t : Fin (n + 1), (column o (x (Fin.last m, t)) : ℝ) -
    (column o (D.start (Fin.last m)) : ℝ) - chordSlope D (Fin.last m) * t.val < -y

theorem eventProbability_mono {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    {E F : Array m n B → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ x, E x → F x) : eventProbability W o D E ≤ eventProbability W o D F := by
  unfold eventProbability
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h x (Finset.mem_filter.mp hx).2⟩)
      (fun x _ _ => weight_nonneg W o D x))
    (partition_nonneg W o D)

private theorem stochasticDomination_decreasing {m n B : ℕ} (W : Weights) (hW : W.admissible) (o : ℤ)
    {low high : Data m n B} (h : low.Ordered high)
    (hL : 0 < partition W o low) (hH : 0 < partition W o high)
    (E : Array m n B → Prop) [DecidablePred E]
    (hE : ∀ ⦃x y⦄, x ≤ y → E y → E x) :
    eventProbability W o high E ≤ eventProbability W o low E := by
  have hCmp := stochasticDomination W hW o h hL hH (fun x => ¬ E x)
    (fun _ _ hxy h1 h2 => h1 (hE hxy h2))
  change Gibbs.probabilityOn Finset.univ (weight W o low) (fun x => ¬ E x) ≤
    Gibbs.probabilityOn Finset.univ (weight W o high) (fun x => ¬ E x) at hCmp
  rw [Gibbs.probabilityOn_compl_of_partition_pos _ _ E hL,
    Gibbs.probabilityOn_compl_of_partition_pos _ _ E hH] at hCmp
  exact (sub_le_sub_iff_left _).mp hCmp

private theorem free_ordered_of_endpoints {m n B : ℕ} {low high : Data m n B}
    (hLowL : low.lower = Wall.absent n) (hHighU : high.upper = Wall.absent n)
    (hs : ∀ j, low.start j ≤ high.start j) (hf : ∀ j, low.finish j ≤ high.finish j) :
    low.Ordered high := by
  refine ⟨hs, hf, ?_, ?_, ?_, ?_⟩
  · intro t u hh
    rw [hLowL] at hh
    cases hh
  · intro t u hh
    rw [hHighU] at hh
    cases hh
  · intro t u hh
    rw [hLowL] at hh
    cases hh
  · intro t u hh
    rw [hHighU] at hh
    cases hh

private theorem endpoints_antitone_of_part_pos {m n B : ℕ} {W : Weights} {o : ℤ} {D : Data m n B}
    (hD : 0 < partition W o D) : Antitone D.start ∧ Antitone D.finish := by
  obtain ⟨x, hx⟩ := partition_pos_iff_feasible.mp hD
  have hT (t : Fin (n + 1)) : Antitone (fun j => x (j, t)) :=
    Fin.antitone_iff_succ_le.mpr fun j => (show x (j.succ, t) < x (j.castSucc, t) from hx (.order j t)).le
  have hS : D.start = fun j => x (j, 0) := funext fun j =>
    (show x (j, 0) = D.start j from hx (.start j)).symm
  have hF : D.finish = fun j => x (j, Fin.last n) := funext fun j =>
    (show x (j, Fin.last n) = D.finish j from hx (.finish j)).symm
  exact ⟨hS ▸ hT 0, hF ▸ hT (Fin.last n)⟩

private theorem start_le_finish_of_slope_pos {m n B : ℕ} (D : Data m n B) (i : Fin (m + 1))
    (h : 0 < chordSlope D i) : (D.start i).val ≤ (D.finish i).val := by
  by_contra! hh
  simp [chordSlope, Nat.sub_eq_zero_of_le hh.le] at h

set_option maxHeartbeats 1200000 in
/-- Extremal free-bridge deviations follow from comparison with separated
parallel chords. The two capacity conditions explicitly allow the endpoint shifts. -/
theorem exists_freeMulti_chord_tails (W : Weights) (hW : W.admissible) (m : ℕ)
    {α β : ℝ} (hα : 0 < α) :
    ∃ k ≥ 1, ∃ C > 0, ∃ c > 0, ∀ {n B : ℕ} (hn : 0 < n) (o : ℤ)
      (D : Data m n B) (hD : 0 < partition W o D),
      D.lower = Wall.absent n → D.upper = Wall.absent n →
      chordSlope D 0 ∈ Icc α β → chordSlope D (Fin.last m) ∈ Icc α β →
      ∀ q : ℕ, 2 * k * Real.sqrt n + β < q →
      (D.finish 0).val + m * q < B → m * q ≤ (D.start (Fin.last m)).val →
      ∀ y : ℝ, 0 ≤ y →
        (by classical exact eventProbability W o D (topAboveChord o D ((m * q : ℕ) + y))) ≤
          C * Real.exp (-c * min (y ^ 2 / n) y) ∧
        (by classical exact eventProbability W o D (bottomBelowChord o D ((m * q : ℕ) + y))) ≤
          C * Real.exp (-c * min (y ^ 2 / n) y) := by
  classical
  obtain ⟨k, hk, C, hC, c, hc, hPar⟩ := exists_parallelFree_chordDeviation_tail W hW m hα
  refine ⟨k, hk, C, hC, c, hc, ?_⟩
  intro n B hn o D hD hDlo hDhi hTop hBottom q hGap hTopSpace hBottomSpace y hy
  obtain ⟨hS, hF⟩ := endpoints_antitone_of_part_pos hD
  let topStart := (D.start 0).val
  let topInc := (D.finish 0).val - topStart
  let botStart := (D.start (Fin.last m)).val
  let botInc := (D.finish (Fin.last m)).val - botStart
  let b := botStart - m * q
  have ht := start_le_finish_of_slope_pos D 0 (hα.trans_le hTop.1)
  have hb := start_le_finish_of_slope_pos D (Fin.last m) (hα.trans_le hBottom.1)
  have hTopCap : topStart + topInc + m * q < B := by
    dsimp only [topInc, topStart]
    rwa [Nat.add_sub_of_le ht]
  have hb₀ : b + m * q = botStart := Nat.sub_add_cancel hBottomSpace
  have hBotCap : b + botInc + m * q < B := by
    have hF' := (D.finish (Fin.last m)).isLt
    dsimp only [botInc] at *
    have hEq : botStart + ((D.finish (Fin.last m)).val - botStart) = (D.finish (Fin.last m)).val :=
      Nat.add_sub_of_le hb
    omega
  let up := parallelFreeData m n B topStart topInc q hTopCap
  let dn := parallelFreeData m n B b botInc q hBotCap
  obtain ⟨hUp, hUpTail⟩ := hPar hn hTopCap o hTop hGap
  obtain ⟨hDn, hDnTail⟩ := hPar hn hBotCap o hBottom hGap
  have hOrdUp : D.Ordered up := by
    apply free_ordered_of_endpoints hDlo rfl
    · intro j
      exact (hS (Fin.zero_le j)).trans (show D.start 0 ≤ up.start j from by
        change topStart ≤ topStart + (m - j.val) * q; omega)
    · intro j
      exact (hF (Fin.zero_le j)).trans (show D.finish 0 ≤ up.finish j from by
        change (D.finish 0).val ≤ topStart + topInc + (m - j.val) * q
        dsimp only [topInc, topStart]
        omega)
  have hOrdDn : dn.Ordered D := by
    apply free_ordered_of_endpoints rfl hDhi
    · intro j
      apply le_trans _ (hS (Fin.le_last j))
      change b + (m - j.val) * q ≤ botStart
      rw [← hb₀]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    · intro j
      apply le_trans _ (hF (Fin.le_last j))
      change b + botInc + (m - j.val) * q ≤ (D.finish (Fin.last m)).val
      have ht' := Nat.mul_le_mul_right q (Nat.sub_le m j.val)
      dsimp only [botInc] at *
      omega
  let E := topAboveChord o D ((m * q : ℕ) + y)
  let F := bottomBelowChord o D ((m * q : ℕ) + y)
  have hM (x z : Array m n B) (hx : x ≤ z) (j : Fin (m + 1)) (t : Fin (n + 1)) :
      (column o (x (j, t)) : ℝ) ≤ (column o (z (j, t)) : ℝ) := by
    simp only [column, Int.cast_add, Int.cast_natCast, add_le_add_iff_left]
    exact_mod_cast (hx (j, t) : x (j, t) ≤ z (j, t))
  have hInc : ∀ ⦃x z⦄, x ≤ z → E x → E z := by
    rintro x z hx ⟨t, ht⟩
    exact ⟨t, ht.trans_le (sub_le_sub_right (sub_le_sub_right (hM x z hx 0 t) _) _)⟩
  have hDec : ∀ ⦃x z⦄, x ≤ z → F z → F x := by
    rintro x z hx ⟨t, ht⟩
    exact ⟨t, (sub_le_sub_right (sub_le_sub_right (hM x z hx (Fin.last m) t) _) _).trans_lt ht⟩
  have hStartUp : (column o (up.start 0) : ℝ) =
      (column o (D.start 0) : ℝ) + ((m * q : ℕ) : ℝ) := by
    simp [up, column, topStart, add_assoc]
  have hStartDn : (column o (dn.start (Fin.last m)) : ℝ) + ((m * q : ℕ) : ℝ) =
      (column o (D.start (Fin.last m)) : ℝ) := by
    have hh : (b : ℝ) + ((m * q : ℕ) : ℝ) = (botStart : ℝ) := by exact_mod_cast hb₀
    simp only [dn, column, parallelFreeData_start_val, Fin.val_last, Nat.sub_self, zero_mul, Nat.add_zero,
      Int.cast_add, Int.cast_natCast]
    linarith only [hh]
  have hTopSubset (x : Array m n B) (hx : E x) :
      scalarColumns o (rankPath x 0) ∈ absoluteChordEvent (column o (up.start 0)) ((topInc : ℝ) / n) y := by
    obtain ⟨t, ht⟩ := hx
    refine ⟨t, ?_⟩
    change y < |(column o (x (0, t)) : ℝ) - (column o (up.start 0) : ℝ) - chordSlope D 0 * t.val|
    apply lt_of_lt_of_le _ (le_abs_self _)
    change ((m * q : ℕ) : ℝ) + y <
      (column o (x (0, t)) : ℝ) - (column o (D.start 0) : ℝ) - chordSlope D 0 * t.val at ht
    linarith only [ht, hStartUp]
  have hBotSubset (x : Array m n B) (hx : F x) :
      scalarColumns o (rankPath x (Fin.last m)) ∈
        absoluteChordEvent (column o (dn.start (Fin.last m))) ((botInc : ℝ) / n) y := by
    obtain ⟨t, ht⟩ := hx
    refine ⟨t, ?_⟩
    change y < |(column o (x (Fin.last m, t)) : ℝ) -
      (column o (dn.start (Fin.last m)) : ℝ) - chordSlope D (Fin.last m) * t.val|
    apply lt_of_lt_of_le _ (neg_le_abs _)
    change (column o (x (Fin.last m, t)) : ℝ) -
      (column o (D.start (Fin.last m)) : ℝ) - chordSlope D (Fin.last m) * t.val <
        -(((m * q : ℕ) : ℝ) + y) at ht
    linarith only [ht, hStartDn]
  exact ⟨(stochasticDomination W hW o hOrdUp hD hUp E hInc).trans
      ((eventProbability_mono W o up hTopSubset).trans (hUpTail 0 y hy)),
    (stochasticDomination_decreasing W hW o hOrdDn hDn hD F hDec).trans
      ((eventProbability_mono W o dn hBotSubset).trans (hDnTail (Fin.last m) y hy))⟩

end

end SixVertexJams.RowBridge
