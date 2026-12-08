import SixVertexJams.AnchoredProbeDecomposition

/-!
# Blocks covering a fixed arctic time window
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Cut equal blocks on the two sides of the anchor, shortening them
if a small system has insufficient rows. -/
def anchoredProbeBlockLength {N : ℕ} (a : Fin N) (S H : ℝ) : ℕ :=
  min ⌊S * H⌋₊ (min a.val (N - a.val))

theorem anchoredProbeBlockLength_le_left {N : ℕ} (a : Fin N) (S H : ℝ) :
    anchoredProbeBlockLength a S H ≤ a.val :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem anchoredProbeBlockLength_le_right {N : ℕ} (a : Fin N) (S H : ℝ) :
    a.val + anchoredProbeBlockLength a S H ≤ N := by
  have h := (min_le_right ⌊S * H⌋₊ _).trans (min_le_right (a.val) (N - a.val))
  have ha := a.isLt
  unfold anchoredProbeBlockLength
  omega

theorem tendsto_anchoredProbeBlockLength {N : ℕ → ℕ} (a : ∀ j, Fin (N j))
    {H : ℕ → ℝ} (hH₀ : ∀ j, 0 < H j) (hH : Tendsto H atTop atTop)
    (hSmall : Tendsto (fun j => H j / (N j : ℝ)) atTop (𝓝 0))
    {y S : ℝ} (hy : y ∈ Ioo 0 1)
    (ha : Tendsto (fun j => ((a j).val : ℝ) / (N j : ℝ)) atTop (𝓝 y))
    (hS : 0 < S) :
    Tendsto (fun j => anchoredProbeBlockLength (a j) S (H j)) atTop atTop ∧
    Tendsto (fun j => (anchoredProbeBlockLength (a j) S (H j) : ℝ) / H j) atTop (𝓝 S) := by
  let M (j : ℕ) := ⌊S * H j⌋₊
  have hB (j : ℕ) : (M j : ℝ) ≤ S * H j ∧ S * H j < (M j : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg hS.le (hH₀ j).le), Nat.lt_floor_add_one _⟩
  have heq : ∀ᶠ j in atTop, M j = anchoredProbeBlockLength (a j) S (H j) := by
    let δ := min y (1 - y) / 2
    have hδ : 0 < δ := half_pos (lt_min hy.1 (sub_pos.mpr hy.2))
    have hδy : δ < y := (div_lt_self (lt_min hy.1 (sub_pos.mpr hy.2)) (by norm_num)).trans_le (min_le_left _ _)
    have hδy' : δ < 1 - y :=
      (div_lt_self (lt_min hy.1 (sub_pos.mpr hy.2)) (by norm_num)).trans_le (min_le_right _ _)
    have hT : ∀ᶠ j in atTop, S * (H j / (N j : ℝ)) < δ := by
      have hc := hSmall.const_mul S
      rw [mul_zero] at hc
      exact hc (Iio_mem_nhds hδ)
    have hA : ∀ᶠ j in atTop, δ < ((a j).val : ℝ) / (N j : ℝ) :=
      ha (Ioi_mem_nhds hδy)
    have hA' : ∀ᶠ j in atTop, ((a j).val : ℝ) / (N j : ℝ) < 1 - δ :=
      ha (Iio_mem_nhds (by linarith only [hδy']))
    filter_upwards [hT, hA, hA'] with j hj hjA hjA'
    have hN : 0 < (N j : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (a j).isLt
    have hC : S * H j < δ * (N j : ℝ) := (div_lt_iff₀ hN).mp (by simpa only [mul_div_assoc] using hj)
    have hL : M j ≤ (a j).val := by
      exact_mod_cast (hB j).1.trans ((hC.trans ((lt_div_iff₀ hN).mp hjA)).le)
    have hR : M j ≤ N j - (a j).val := by
      have hQ := (div_lt_iff₀ hN).mp hjA'
      have h := (hB j).1
      have h' : (M j : ℝ) ≤ (N j : ℝ) - ((a j).val : ℝ) := by linarith only [hC, hQ, h]
      rw [← Nat.cast_sub (a j).isLt.le] at h'
      exact_mod_cast h'
    change M j = min (M j) _
    exact (min_eq_left (le_min hL hR)).symm
  have hM : Tendsto M atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hE := (hH.const_mul_atTop hS).eventually_ge_atTop ((b : ℝ) + 1)
    filter_upwards [hE] with j hj
    exact_mod_cast (show (b : ℝ) ≤ (M j : ℝ) by linarith only [(hB j).2, hj])
  refine ⟨hM.congr' heq, ?_⟩
  have hR : Tendsto (fun j => (M j : ℝ) / H j) atTop (𝓝 S) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hH) (fun _ => dist_nonneg) (fun j => ?_)
    rw [Real.dist_eq, div_sub' (hH₀ j).ne', abs_div, abs_of_pos (hH₀ j), mul_comm (H j)]
    have hA : |(M j : ℝ) - S * H j| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [(hB j).1, (hB j).2]
    exact (div_le_div_of_nonneg_right hA (hH₀ j).le).trans_eq (one_div _)
  apply hR.congr'
  filter_upwards [heq] with j hj
  rw [hj]

theorem eventually_anchoredProbeBlock_window {N M : ℕ → ℕ} (a : ∀ j, Fin (N j))
    {H center : ℕ → ℝ} (hH₀ : ∀ j, 0 < H j) {T S : ℝ} (hTS : T < S)
    (hM : Tendsto (fun j => (M j : ℝ) / H j) atTop (𝓝 S))
    (hShift : Tendsto (fun j => (center j - (a j).val) / H j) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc (-T) T,
      |center j + H j * t - (a j).val| ≤ (M j : ℝ) := by
  let δ := (S - T) / 3
  have hδ : 0 < δ := by unfold δ; linarith only [hTS]
  have hD : T + δ < S := by unfold δ; linarith only [hTS]
  have hδ' : ∀ᶠ j in atTop, |(center j - (a j).val) / H j| < δ := by
    have h := (Metric.tendsto_nhds.mp hShift) δ hδ
    simpa only [Real.dist_eq, sub_zero] using h
  have hM' : ∀ᶠ j in atTop, T + δ < (M j : ℝ) / H j :=
    hM (Ioi_mem_nhds hD)
  filter_upwards [hδ', hM'] with j hj hJM
  intro t ht
  let o := (center j - (a j).val) / H j
  have hEq : center j + H j * t - (a j).val = (t + o) * H j := by
    unfold o
    field_simp [(hH₀ j).ne']
    ring
  rw [hEq, abs_mul, abs_of_pos (hH₀ j)]
  apply (le_div_iff₀ (hH₀ j)).mp
  have ht' : |t| ≤ T := abs_le.mpr ht
  exact (abs_add_le _ _).trans ((add_le_add ht' hj.le).trans hJM.le)

end

end SixVertexJams.Probe
