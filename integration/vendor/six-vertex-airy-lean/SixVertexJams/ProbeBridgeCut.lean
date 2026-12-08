import SixVertexJams.ProbeBridgeCompletionGeometry

/-!
# Splitting a growing walk at a deterministic time
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Brownian
open scoped Topology

noncomputable section

def bridgeCut (a : ℝ) (n : ℕ) : ℕ := max 1 ⌊a * (n : ℝ)⌋₊

theorem bridgeCut_pos (a : ℝ) (n : ℕ) : 0 < bridgeCut a n :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem bridgeCut_lt {a : ℝ} (ha : a ∈ Ioo 0 1) {n : ℕ} (hn : 2 ≤ n) : bridgeCut a n < n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply max_lt (by omega)
  have h := (Nat.floor_le (mul_nonneg ha.1.le hN.le)).trans_lt
    (show a * (n : ℝ) < (n : ℝ) by exact mul_lt_of_lt_one_left hN ha.2)
  exact_mod_cast h

theorem bridgeCut_frac_mem {a : ℝ} (ha : a ∈ Ioo 0 1) {n : ℕ} (hn : 2 ≤ n) :
    (bridgeCut a n : ℝ) / (n : ℝ) ∈ Ioo 0 1 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨div_pos (by exact_mod_cast bridgeCut_pos a n) hN,
    (div_lt_one hN).mpr (by exact_mod_cast bridgeCut_lt ha hn)⟩

theorem abs_bridgeCut_sub {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    |(bridgeCut a n : ℝ) - a * (n : ℝ)| ≤ 1 := by
  let x := a * (n : ℝ)
  have hx : 0 ≤ x := mul_nonneg ha (Nat.cast_nonneg _)
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hL : (⌊x⌋₊ : ℝ) ≤ (bridgeCut a n : ℝ) := by exact_mod_cast le_max_right 1 ⌊x⌋₊
  change |(bridgeCut a n : ℝ) - x| ≤ (1 : ℝ)
  rw [abs_le]
  constructor
  · linarith only [h2, hL]
  change ((max 1 ⌊x⌋₊ : ℕ) : ℝ) - x ≤ 1
  rw [Nat.cast_max, Nat.cast_one, ← max_sub_sub_right]
  exact max_le (by linarith only [hx]) (by linarith only [h1])

theorem tendsto_bridgeCut_frac {a : ℝ} (ha : 0 ≤ a) (n : ℕ → ℕ) (hN : Tendsto n atTop atTop) :
    Tendsto (fun j => (bridgeCut a (n j) : ℝ) / (n j : ℝ)) atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp hN))
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [hN.eventually_gt_atTop 0] with j hj
  have h : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hj
  rw [Real.dist_eq, div_sub' h.ne', abs_div, abs_of_pos h, mul_comm (n j : ℝ)]
  exact (div_le_div_of_nonneg_right (abs_bridgeCut_sub ha (n j)) h.le).trans_eq (one_div _)

theorem tendsto_lengths_of_frac {n k : ℕ → ℕ} (hN : Tendsto n atTop atTop)
    {a : ℝ} (ha : 0 < a)
    (hK : Tendsto (fun j => (k j : ℝ) / (n j : ℝ)) atTop (𝓝 a)) :
    Tendsto k atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hA : 0 < a / 2 := by positivity
  have he : a / 2 < a := by linarith only [ha]
  have hD₀ : Tendsto (fun j => (a / 2) * (n j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hA
  have hD := hD₀.eventually_ge_atTop (b : ℝ)
  have hE : ∀ᶠ j in atTop, a / 2 < (k j : ℝ) / (n j : ℝ) := hK (Ioi_mem_nhds he)
  filter_upwards [hE, hD, hN.eventually_gt_atTop 0] with j hj hD' hjN
  have h : 0 < (n j : ℝ) := by exact_mod_cast hjN
  exact_mod_cast hD'.trans ((lt_div_iff₀ h).mp hj).le

end

end SixVertexJams.Probe
