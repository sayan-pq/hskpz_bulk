import SixVertexJams.FreeBridgeExtremalTails

namespace SixVertexJams

noncomputable section

namespace RowBridge

def chordColumn {m n B : ℕ} (o : ℤ) (D : Data m n B) (j : Fin (m + 1))
    (t : Fin (n + 1)) : ℝ :=
  (column o (D.start j) : ℝ) + chordSlope D j * t.val

theorem chordColumn_eq_interpolation {m n B : ℕ} (o : ℤ) (D : Data m n B)
    (j : Fin (m + 1)) (t : Fin (n + 1)) (hn : 0 < n) (h : D.start j ≤ D.finish j) :
    chordColumn o D j t =
      (1 - (t.val : ℝ) / n) * (column o (D.start j) : ℝ) +
        ((t.val : ℝ) / n) * (column o (D.finish j) : ℝ) := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold chordColumn chordSlope column
  push_cast [Nat.cast_sub h]
  field_simp
  ring

theorem partition_free_pos_of_partition_pos {m n B : ℕ} (W : Weights) (hW : W.admissible) (o : ℤ)
    (D : Data m n B) (h : 0 < partition W o D) : 0 < partition W o D.free :=
  h.trans_le (Finset.sum_le_sum fun x _ => weight_le_free W hW o D x)

end RowBridge

namespace WindowLowerTail

open Set RowBridge

set_option maxHeartbeats 1200000 in
/-- The quantitative free-bridge deviations supply the finite witness
bound once the top and bottom chords have the indicated margins. -/
theorem exists_probability_low_wall_le_of_chord_margins (W : Weights) (hW : W.admissible)
    (m : ℕ) {α β : ℝ} (hα : 0 < α) :
    ∃ k ≥ 1, ∃ C > 0, ∃ c > 0, ∀ {N n : ℕ} (_hn : 0 < n)
      (B : Resampling.Block N m n) (_hTop : B.firstRank = 0)
      (good : RowBridge.Data m n N → Prop)
      (t₀ : Fin (n + 1)) (z : ℝ) {a v gap y p : ℝ}
      (_hgap : 0 ≤ gap) (_hv : v ≤ gap) (_hy : 0 ≤ y) (_hp : p < 1 / 2)
      (_hTail : C * Real.exp (-c * min (y ^ 2 / n) y) ≤ p)
      (q : ℕ) (_hQ : 2 * k * Real.sqrt n + β < q)
      (_hGood : ∀ σ : Configuration N, let D := B.data (Configuration.pathCoordinatesEquiv N σ)
        good D →
        chordSlope D 0 ∈ Icc α β ∧ chordSlope D (Fin.last m) ∈ Icc α β ∧
        (D.finish 0).val + m * q < N ∧ m * q ≤ (D.start (Fin.last m)).val ∧
        (∀ t : Fin (n + 1), (D.lower.height t : ℝ) ≤ a + v * t.val) ∧
        chordColumn 0 D 0 t₀ + ((m * q : ℕ) : ℝ) + y ≤ z ∧
        (∀ t : Fin (n + 1), a + v * t.val + gap + ((m * q : ℕ) : ℝ) + y <
          chordColumn 0 D (Fin.last m) t)),
      probabilityOnConfigurations W (fun σ => good (B.data (Configuration.pathCoordinatesEquiv N σ))) ≤
        probabilityOnConfigurations W (fun σ => (column 0
          (B.extract (Configuration.pathCoordinatesEquiv N σ) (0, t₀)) : ℝ) ≤ z) / (1 - p / (1 - p)) := by
  classical
  obtain ⟨k, hk, C, hC, c, hc, hFree⟩ := exists_freeMulti_chord_tails W hW m hα
  refine ⟨k, hk, C, hC, c, hc, ?_⟩
  intro N n hn B hTop good t₀ z a v gap y p hgap hv hy hp hTail q hQ hGood
  let E (x : Array m n N) := z < (column 0 (x (0, t₀)) : ℝ)
  have hNeg : (fun σ : Configuration N => (column 0
      (B.extract (Configuration.pathCoordinatesEquiv N σ) (0, t₀)) : ℝ) ≤ z) =
      (fun σ => ¬ E (B.extract (Configuration.pathCoordinatesEquiv N σ))) := by
    funext σ
    exact propext not_lt.symm
  rw [hNeg]
  refine probability_low_wall_le_midpoint_failure B hTop W hW good E hgap hv
    (by linarith : 0 < 1 - p) (by linarith : p < 1 - p)
    (fun σ h => (hGood σ h).2.2.2.2.1) ?_
  intro σ
  dsimp only
  intro h
  let P := Configuration.pathCoordinatesEquiv N σ
  let D := B.data P
  obtain ⟨hS, hF, hSp, hBp, -, hTopMargin, hBottomMargin⟩ := hGood σ h
  have hPart : 0 < RowBridge.partition W 0 D :=
    partition_pos_iff_feasible.mpr ⟨B.extract P, (B.compatible_iff_allowed P _).mp (B.extract_compatible rfl)⟩
  have hFreePart := partition_free_pos_of_partition_pos W hW 0 D hPart
  have hSlopeTop : chordSlope D.free 0 ∈ Icc α β := hS
  have hSlopeBottom : chordSlope D.free (Fin.last m) ∈ Icc α β := hF
  obtain ⟨hTopFree, hBottomFree⟩ := hFree hn 0 D.free hFreePart rfl rfl hSlopeTop hSlopeBottom
    q hQ hSp hBp y hy
  let bad := bottomBelowChord 0 D.free ((m * q : ℕ) + y)
  have hComp : 1 - p ≤ eventProbability W 0 D.free (fun x => ¬ bad x) := by
    change 1 - p ≤ Gibbs.probabilityOn Finset.univ (RowBridge.weight W 0 D.free) (fun x => ¬ bad x)
    rw [Gibbs.probabilityOn_compl_of_partition_pos _ _ bad hFreePart]
    exact sub_le_sub_left (hBottomFree.trans hTail) _
  have hLower : ∀ x, ¬ bad x →
      ∀ t : Fin (n + 1), a + v * t.val + gap < (column 0 (x (Fin.last m, t)) : ℝ) := by
    intro x hx t
    have hn : -(((m * q : ℕ) : ℝ) + y) ≤
        (column 0 (x (Fin.last m, t)) : ℝ) - (column 0 (D.start (Fin.last m)) : ℝ) -
          chordSlope D (Fin.last m) * t.val := le_of_not_gt fun hbad => hx ⟨t, hbad⟩
    have hd := hBottomMargin t
    unfold chordColumn at hd
    linarith only [hn, hd]
  have hUpper : ∀ x, E x → topAboveChord 0 D.free ((m * q : ℕ) + y) x := by
    intro x hx
    refine ⟨t₀, ?_⟩
    change z < (column 0 (x (0, t₀)) : ℝ) at hx
    unfold chordColumn at hTopMargin
    change ((m * q : ℕ) : ℝ) + y <
      (column 0 (x (0, t₀)) : ℝ) - (column 0 (D.start 0) : ℝ) - chordSlope D 0 * t₀.val
    linarith only [hTopMargin, hx]
  exact ⟨hFreePart, hComp.trans (eventProbability_mono W 0 D.free hLower),
    (eventProbability_mono W 0 D.free hUpper).trans (hTopFree.trans hTail)⟩

end WindowLowerTail

end

end SixVertexJams
