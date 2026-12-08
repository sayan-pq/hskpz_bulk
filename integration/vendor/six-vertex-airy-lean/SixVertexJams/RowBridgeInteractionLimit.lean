import SixVertexJams.RowBridgeNormalizedPath
import SixVertexJams.BridgeAcceptanceLimits
import SixVertexJams.BrownianBlockWall

namespace SixVertexJams.RowBridge

open Set Filter Brownian LineEnsemble
open scoped Topology

noncomputable section

theorem bridgeGrid_adjacent_distance {n : ℕ} (hn : 0 < n) (t : Fin n) :
    dist (bridgeGrid n t.succ) (bridgeGrid n t.castSucc) = 1 / (n : ℝ) := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  change dist ((t.succ.val : ℝ) / n) ((t.castSucc.val : ℝ) / n) = _
  rw [Real.dist_eq, ← sub_div]
  simp only [Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    abs_of_nonneg (div_nonneg zero_le_one hN.le)]

theorem exists_bridgeGrid_close {n : ℕ} (hn : 0 < n) (t : UnitTime) :
    ∃ i : Fin (n + 1), dist (bridgeGrid n i) t ≤ 1 / (n : ℝ) := by
  let u := (n : ℝ) * (t : ℝ)
  let q := ⌊u⌋₊
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : 0 ≤ u := mul_nonneg hN.le t.property.1
  have huN : u ≤ (n : ℝ) := mul_le_of_le_one_right hN.le t.property.2
  have hq : q ≤ n := by exact_mod_cast (Nat.floor_le hu).trans huN
  refine ⟨⟨q, Nat.lt_succ_of_le hq⟩, ?_⟩
  change dist ((q : ℝ) / n) (t : ℝ) ≤ 1 / (n : ℝ)
  have hQ : (q : ℝ) / n ≤ t := (div_le_iff₀ hN).2 (by
    rw [mul_comm]
    exact Nat.floor_le hu)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hQ)]
  have h := Nat.lt_floor_add_one u
  have hh : (t : ℝ) - (q : ℝ) / n = (u - (q : ℝ)) / n := by
    dsimp only [u]
    field_simp
  rw [neg_sub, hh, div_le_div_iff_of_pos_right hN]
  linarith only [h]

theorem tendsto_bridgeGrid_mesh {n : ℕ → ℕ} (hN : Tendsto n atTop atTop) :
    Tendsto (fun i => 1 / (n i : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp hN))

private theorem rescaledArray_uniform_at_grid {m : ℕ} {n B : ℕ → ℕ}
    (o : ℕ → ℤ) (a v R : ℕ → ℝ) (x : ∀ i, Array m (n i) (B i))
    (hn : ∀ i, 0 < n i) {g : Block m}
    (hX : Tendsto (fun i => rescaledArray (o i) (a i) (v i) (R i) (x i)) atTop (𝓝 g)) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ (j : Fin (m + 1)) (t : Fin (n i + 1)),
      |rescaleColumn (a i) (v i) (R i) t (column (o i) (x i (j, t))) - g j (bridgeGrid (n i) t)| ≤ ε := by
  intro ε hε
  apply eventually_all.mpr
  intro j
  have hj : Tendsto (fun i => rescaledArray (o i) (a i) (v i) (R i) (x i) j) atTop (𝓝 (g j)) :=
    (continuous_apply j : Continuous (fun y : Block m => y j)).continuousAt.tendsto.comp hX
  filter_upwards [Metric.tendsto_nhds.mp hj ε hε] with i hi t
  rw [← rescaledArray_grid (hn i) (o i) (a i) (v i) (R i) (x i) j t, ← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist _).trans hi.le

def lowerWallPath (a b : ℝ) (k m : ℕ) (L : Ensemble) : UnitPath :=
  (L (k + m + 1)).comp (physicalTime a b)

def upperWallPath (a b : ℝ) (k : ℕ) (L : Ensemble) : UnitPath :=
  (L (k - 1)).comp (physicalTime a b)

set_option maxHeartbeats 1000000 in
theorem eventually_interactionWeight_one_of_acceptsBlock {m : ℕ} {n B : ℕ → ℕ}
    (W : Weights) (o : ℕ → ℤ) (D : ∀ i, Data m (n i) (B i)) (x : ∀ i, Array m (n i) (B i))
    (a v R : ℕ → ℝ) (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hR : ∀ i, 0 < R i) (hDrift : Tendsto (fun i => v i / R i) atTop (𝓝 0))
    (a₀ b₀ : ℝ) (k : ℕ) (L : Ensemble) (g : Block m)
    (hAccept : AcceptsBlock a₀ b₀ k m L g)
    (hX : Tendsto (fun i => rescaledArray (o i) (a i) (v i) (R i) (x i)) atTop (𝓝 g))
    (hNoUpper : k = 0 → ∀ i, (D i).upper = Wall.absent (n i))
    (hLower : ∀ ε > 0, ∀ᶠ i in atTop, ∀ t : Fin (n i + 1),
      |rescaleColumn (a i) (v i) (R i) t ((D i).lower.height t) - lowerWallPath a₀ b₀ k m L (bridgeGrid (n i) t)| ≤ ε)
    (hUpper : ∀ ε > 0, ∀ᶠ i in atTop, 0 < k → ∀ t : Fin (n i + 1),
      |rescaleColumn (a i) (v i) (R i) t ((D i).upper.height t) - upperWallPath a₀ b₀ k L (bridgeGrid (n i) t)| ≤ ε) :
    ∀ᶠ i in atTop, interactionWeight W (o i) (D i) (x i) = 1 := by
  let lo := lowerWallPath a₀ b₀ k m L
  let upper := if 0 < k then upperWallPath a₀ b₀ k L else g 0 + ContinuousMap.const UnitTime 1
  have hLo : ∀ t, lo t < g (Fin.last m) t := hAccept.2.1
  have hHi : ∀ t, g 0 t < upper t := by
    by_cases hk : 0 < k
    · simpa only [upper, upperWallPath, if_pos hk] using! hAccept.2.2 hk
    · intro t
      simp only [upper, if_neg hk, ContinuousMap.add_apply, ContinuousMap.const_apply, lt_add_iff_pos_right, zero_lt_one]
  obtain ⟨gap, hGap, hG, hL, hU⟩ := exists_uniform_separation_gap g lo upper hAccept.1 hLo hHi
  have hTrend : ∀ᶠ i in atTop, v i < R i * gap := by
    filter_upwards [hDrift.eventually_lt_const hGap] with i hi
    exact lt_of_lt_of_eq ((div_lt_iff₀ (hR i)).mp hi) (mul_comm _ _)
  have hMesh : ∀ δ > 0, ∀ᶠ i in atTop, ∀ t : Fin (n i), dist (bridgeGrid (n i) t.succ)
      (bridgeGrid (n i) t.castSucc) < δ := by
    intro δ hδ
    filter_upwards [(tendsto_bridgeGrid_mesh hN).eventually_lt_const hδ] with i hi t
    rwa [bridgeGrid_adjacent_distance (hn i)]
  apply eventually_interactionWeight_one_of_uniform_separation W o D x (fun i => bridgeGrid (n i))
    a v R g lo upper hGap (Eventually.of_forall hR) hTrend hMesh hG hL hU
    (rescaledArray_uniform_at_grid o a v R x hn hX)
  · intro ε hε
    filter_upwards [hLower ε hε] with i hi _
    exact hi
  · intro ε hε
    filter_upwards [hUpper ε hε] with i hi hne
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => hne (hNoUpper h i)
    simpa only [upper, if_pos hk] using hi hk

private theorem interactionWeight_zero_of_order_crossing {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (x : Array m n B) (j : Fin m) (t : Fin (n + 1))
    (h : column o (x (j.castSucc, t)) < column o (x (j.succ, t))) : interactionWeight W o D x = 0 := by
  unfold interactionWeight
  apply Finset.prod_eq_zero (Finset.mem_univ (Factor.order j t))
  change contactPair 0 (column o (x (j.succ, t))) (column o (x (j.castSucc, t))) = 0
  simp [contactPair, not_lt_of_ge h.le]

private theorem interactionWeight_zero_of_lower_crossing {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (x : Array m n B) (t : Fin (n + 1)) (hAt : D.lower.orderActive t = true)
    (h : column o (x (Fin.last m, t)) < D.lower.height t) : interactionWeight W o D x = 0 := by
  unfold interactionWeight
  apply Finset.prod_eq_zero (Finset.mem_univ (Factor.lowerOrder t))
  change factorWeight W o D (.lowerOrder t) x = 0
  simp only [factorWeight, Wall.orderAt, hAt, if_true]
  change contactPair 0 (D.lower.height t) (column o (x (Fin.last m, t))) = 0
  simp [contactPair, not_lt_of_ge h.le]

private theorem interactionWeight_zero_of_upper_crossing {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (x : Array m n B) (t : Fin (n + 1)) (hAt : D.upper.orderActive t = true)
    (h : D.upper.height t < column o (x (0, t))) : interactionWeight W o D x = 0 := by
  unfold interactionWeight
  apply Finset.prod_eq_zero (Finset.mem_univ (Factor.upperOrder t))
  change factorWeight W o D (.upperOrder t) x = 0
  simp only [factorWeight, Wall.orderAt, hAt, if_true]
  change contactPair 0 (column o (x (0, t))) (D.upper.height t) = 0
  simp [contactPair, not_lt_of_ge h.le]

private theorem rescaleColumn_lt_iff {n : ℕ} (a v : ℝ) {R : ℝ} (hR : 0 < R)
    (t : Fin (n + 1)) (c d : ℤ) :
    rescaleColumn a v R t c < rescaleColumn a v R t d ↔ c < d := by
  unfold rescaleColumn
  rw [div_lt_div_iff_of_pos_right hR, sub_lt_sub_iff_right, sub_lt_sub_iff_right, Int.cast_lt]

set_option maxHeartbeats 1100000 in
theorem eventually_interactionWeight_zero_of_crossingBlock {m : ℕ} {n B : ℕ → ℕ}
    (W : Weights) (o : ℕ → ℤ) (D : ∀ i, Data m (n i) (B i)) (x : ∀ i, Array m (n i) (B i))
    (a v R : ℕ → ℝ) (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hR : ∀ i, 0 < R i)
    (a₀ b₀ : ℝ) (k : ℕ) (L : Ensemble) (g : Block m)
    (hCross : g ∈ CrossingBlock a₀ b₀ k m L)
    (hX : Tendsto (fun i => rescaledArray (o i) (a i) (v i) (R i) (x i)) atTop (𝓝 g))
    (hLowerActive : ∀ i t, (D i).lower.orderActive t = true)
    (hUpperActive : 0 < k → ∀ i t, (D i).upper.orderActive t = true)
    (hLower : ∀ ε > 0, ∀ᶠ i in atTop, ∀ t : Fin (n i + 1),
      |rescaleColumn (a i) (v i) (R i) t ((D i).lower.height t) - lowerWallPath a₀ b₀ k m L (bridgeGrid (n i) t)| ≤ ε)
    (hUpper : ∀ ε > 0, ∀ᶠ i in atTop, 0 < k → ∀ t : Fin (n i + 1),
      |rescaleColumn (a i) (v i) (R i) t ((D i).upper.height t) - upperWallPath a₀ b₀ k L (bridgeGrid (n i) t)| ≤ ε) :
    ∀ᶠ i in atTop, interactionWeight W (o i) (D i) (x i) = 0 := by
  classical
  let lo := lowerWallPath a₀ b₀ k m L
  let hi := upperWallPath a₀ b₀ k L
  let X (i : ℕ) (j : Fin (m + 1)) (t : Fin (n i + 1)) :=
    rescaleColumn (a i) (v i) (R i) t (column (o i) (x i (j, t)))
  have hDense (t₀ : UnitTime) : ∀ δ > 0, ∀ᶠ i in atTop, ∃ t, dist (bridgeGrid (n i) t) t₀ < δ := by
    intro δ hδ
    filter_upwards [(tendsto_bridgeGrid_mesh hN).eventually_lt_const hδ] with i hi
    obtain ⟨t, ht⟩ := exists_bridgeGrid_close (hn i) t₀
    exact ⟨t, ht.trans_lt hi⟩
  have hA (j : Fin (m + 1)) : ∀ ε > 0, ∀ᶠ i in atTop, ∀ t : Fin (n i + 1),
      |X i j t - g j (bridgeGrid (n i) t)| ≤ ε := by
    intro ε hε
    filter_upwards [rescaledArray_uniform_at_grid o a v R x hn hX ε hε] with i hi t
    exact hi j t
  change ¬ ((∀ j : Fin m, ∀ t : UnitTime, g j.succ t ≤ g j.castSucc t) ∧
    (∀ t : UnitTime, lo t ≤ g (Fin.last m) t) ∧ (0 < k → ∀ t : UnitTime, g 0 t ≤ hi t)) at hCross
  simp only [not_and_or, not_forall, not_le] at hCross
  rcases hCross with ⟨j, t₀, ht⟩ | ⟨t₀, ht⟩ | ⟨hk, t₀, ht⟩
  · have hEv := eventually_sample_crossing_of_continuous_crossing (fun i => bridgeGrid (n i))
      (fun i => X i j.castSucc) (fun i => X i j.succ) (g j.castSucc) (g j.succ) t₀ ht
      (hDense t₀) (hA j.castSucc) (hA j.succ)
    filter_upwards [hEv] with i hi
    obtain ⟨t, ht⟩ := hi
    exact interactionWeight_zero_of_order_crossing W (o i) (D i) (x i) j t
      ((rescaleColumn_lt_iff _ _ (hR i) _ _ _).mp ht)
  · have hEv := eventually_sample_crossing_of_continuous_crossing (fun i => bridgeGrid (n i))
      (fun i => X i (Fin.last m)) (fun i t => rescaleColumn (a i) (v i) (R i) t ((D i).lower.height t))
      (g (Fin.last m)) lo t₀ ht (hDense t₀) (hA (Fin.last m)) hLower
    filter_upwards [hEv] with i hi
    obtain ⟨t, ht⟩ := hi
    exact interactionWeight_zero_of_lower_crossing W (o i) (D i) (x i) t (hLowerActive i t)
      ((rescaleColumn_lt_iff _ _ (hR i) _ _ _).mp ht)
  · have hU : ∀ ε > 0, ∀ᶠ i in atTop, ∀ t : Fin (n i + 1),
        |rescaleColumn (a i) (v i) (R i) t ((D i).upper.height t) - hi (bridgeGrid (n i) t)| ≤ ε := by
      intro ε hε
      exact (hUpper ε hε).mono fun i hi => hi hk
    have hEv := eventually_sample_crossing_of_continuous_crossing (fun i => bridgeGrid (n i))
      (fun i t => rescaleColumn (a i) (v i) (R i) t ((D i).upper.height t)) (fun i => X i 0)
      hi (g 0) t₀ ht (hDense t₀) hU (hA 0)
    filter_upwards [hEv] with i hi
    obtain ⟨t, ht⟩ := hi
    exact interactionWeight_zero_of_upper_crossing W (o i) (D i) (x i) t (hUpperActive hk i t)
      ((rescaleColumn_lt_iff _ _ (hR i) _ _ _).mp ht)

/-- On a strictly ordered limiting path the internal weights of a free
lattice block eventually equal one. -/
theorem eventually_interactionWeight_one_of_ordered_free {m : ℕ} {n B : ℕ → ℕ}
    (W : Weights) (o : ℕ → ℤ) (D : ∀ i, Data m (n i) (B i)) (x : ∀ i, Array m (n i) (B i))
    (a v R : ℕ → ℝ) (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hR : ∀ i, 0 < R i) (hDrift : Tendsto (fun i => v i / R i) atTop (𝓝 0))
    (g : Block m) (hG : ∀ (j : Fin m) (t : UnitTime), g j.succ t < g j.castSucc t)
    (hX : Tendsto (fun i => rescaledArray (o i) (a i) (v i) (R i) (x i)) atTop (𝓝 g))
    (hLower : ∀ i, (D i).lower = Wall.absent (n i))
    (hUpper : ∀ i, (D i).upper = Wall.absent (n i)) :
    ∀ᶠ i in atTop, interactionWeight W (o i) (D i) (x i) = 1 := by
  let lo := g (Fin.last m) - ContinuousMap.const UnitTime 1
  let hi := g 0 + ContinuousMap.const UnitTime 1
  have hLo (t : UnitTime) : lo t < g (Fin.last m) t := by simp [lo]
  have hHi (t : UnitTime) : g 0 t < hi t := by simp [hi]
  obtain ⟨gap, hGap, hGgap, hLgap, hUgap⟩ := exists_uniform_separation_gap g lo hi hG hLo hHi
  have hTrend : ∀ᶠ i in atTop, v i < R i * gap := by
    filter_upwards [hDrift.eventually_lt_const hGap] with i hi
    exact lt_of_lt_of_eq ((div_lt_iff₀ (hR i)).mp hi) (mul_comm _ _)
  have hMesh : ∀ δ > 0, ∀ᶠ i in atTop, ∀ t : Fin (n i), dist (bridgeGrid (n i) t.succ)
      (bridgeGrid (n i) t.castSucc) < δ := by
    intro δ hδ
    filter_upwards [(tendsto_bridgeGrid_mesh hN).eventually_lt_const hδ] with i hi t
    rwa [bridgeGrid_adjacent_distance (hn i)]
  exact eventually_interactionWeight_one_of_uniform_separation W o D x (fun i => bridgeGrid (n i))
    a v R g lo hi hGap (Eventually.of_forall hR) hTrend hMesh hGgap hLgap hUgap
    (rescaledArray_uniform_at_grid o a v R x hn hX)
    (fun _ _ => Eventually.of_forall fun i hi => False.elim (hi (hLower i)))
    (fun _ _ => Eventually.of_forall fun i hi => False.elim (hi (hUpper i)))

theorem eventually_interactionWeight_zero_of_internalCrossing {m : ℕ} {n B : ℕ → ℕ}
    (W : Weights) (o : ℕ → ℤ) (D : ∀ i, Data m (n i) (B i)) (x : ∀ i, Array m (n i) (B i))
    (a v R : ℕ → ℝ) (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hR : ∀ i, 0 < R i)
    (g : Block m) (j : Fin m) (t₀ : UnitTime) (ht : g j.castSucc t₀ < g j.succ t₀)
    (hX : Tendsto (fun i => rescaledArray (o i) (a i) (v i) (R i) (x i)) atTop (𝓝 g)) :
    ∀ᶠ i in atTop, interactionWeight W (o i) (D i) (x i) = 0 := by
  let X (i : ℕ) (j : Fin (m + 1)) (t : Fin (n i + 1)) :=
    rescaleColumn (a i) (v i) (R i) t (column (o i) (x i (j, t)))
  have hDense : ∀ δ > 0, ∀ᶠ i in atTop, ∃ t, dist (bridgeGrid (n i) t) t₀ < δ := by
    intro δ hδ
    filter_upwards [(tendsto_bridgeGrid_mesh hN).eventually_lt_const hδ] with i hi
    obtain ⟨t, ht⟩ := exists_bridgeGrid_close (hn i) t₀
    exact ⟨t, ht.trans_lt hi⟩
  have hA (j : Fin (m + 1)) : ∀ ε > 0, ∀ᶠ i in atTop, ∀ t : Fin (n i + 1),
      |X i j t - g j (bridgeGrid (n i) t)| ≤ ε := by
    intro ε hε
    filter_upwards [rescaledArray_uniform_at_grid o a v R x hn hX ε hε] with i hi t
    exact hi j t
  have hEv := eventually_sample_crossing_of_continuous_crossing (fun i => bridgeGrid (n i))
    (fun i => X i j.castSucc) (fun i => X i j.succ) (g j.castSucc) (g j.succ) t₀ ht
    hDense (hA j.castSucc) (hA j.succ)
  filter_upwards [hEv] with i hi
  obtain ⟨t, ht⟩ := hi
  exact interactionWeight_zero_of_order_crossing W (o i) (D i) (x i) j t
    ((rescaleColumn_lt_iff _ _ (hR i) _ _ _).mp ht)

end

end SixVertexJams.RowBridge
