import SixVertexJams.ArcticBlockGeometry
import SixVertexJams.ProbeWindowSequence

/-!
# Inward rounding of Brownian resampling intervals

Choosing lattice endpoints on the inside of the limiting interval keeps
the limiting exterior evaluations measurable on the finite fibers.
-/

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe
open scoped Topology

noncomputable section

def firstRowAfter (P : Parameters) (n : ℕ) (u t : ℝ) : ℕ := ⌊arcticRowTime P n u t⌋₊ + 1
def lastRowAtOrBefore (P : Parameters) (n : ℕ) (u t : ℝ) : ℕ := ⌊arcticRowTime P n u t⌋₊

theorem arcticGridTime_firstRowAfter (P : Parameters) (n : ℕ) {u t : ℝ} (hu : 0 < u)
    (ht : 0 ≤ arcticRowTime P n u t) :
    arcticGridTime P n u (firstRowAfter P n u t) ∈ Ioc t (t + (probeTimeScale P n u)⁻¹) := by
  let H := probeTimeScale P n u
  let C := probeRowCenter P n u
  let j := ⌊arcticRowTime P n u t⌋₊
  have hH : 0 < H := probeTimeScale_pos P n hu
  have hl : C + H * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : (j : ℝ) ≤ C + H * t := Nat.floor_le ht
  have hi : H⁻¹ * H = 1 := inv_mul_cancel₀ hH.ne'
  simp only [arcticGridTime, probeGridTime, firstRowAfter, Nat.cast_add, Nat.cast_one, mem_Ioc]
  change t < (((j : ℝ) + 1) - C) / H ∧
    (((j : ℝ) + 1) - C) / H ≤ t + H⁻¹
  constructor
  · apply (lt_div_iff₀ hH).mpr
    linarith only [hl]
  · apply (div_le_iff₀ hH).mpr
    nlinarith only [hr, hi]

theorem arcticGridTime_lastRowAtOrBefore (P : Parameters) (n : ℕ) {u t : ℝ} (hu : 0 < u)
    (ht : 0 ≤ arcticRowTime P n u t) :
    arcticGridTime P n u (lastRowAtOrBefore P n u t) ∈ Ioc (t - (probeTimeScale P n u)⁻¹) t := by
  let H := probeTimeScale P n u
  let C := probeRowCenter P n u
  let j := ⌊arcticRowTime P n u t⌋₊
  have hH : 0 < H := probeTimeScale_pos P n hu
  have hl : C + H * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : (j : ℝ) ≤ C + H * t := Nat.floor_le ht
  have hi : H⁻¹ * H = 1 := inv_mul_cancel₀ hH.ne'
  change t - H⁻¹ < ((j : ℝ) - C) / H ∧ ((j : ℝ) - C) / H ≤ t
  constructor
  · apply (lt_div_iff₀ hH).mpr
    nlinarith only [hl, hi]
  · apply (div_le_iff₀ hH).mpr
    linarith only [hr]

theorem eventually_exists_arcticRoundedBlock (P : Parameters) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} {v : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) {a b : ℝ} (hab : a < b) (k m : ℕ) :
    ∀ᶠ j in atTop, ∃ d > 0, ∃ B : Resampling.Block (N j + 1) m d,
      B.firstRank = k ∧ B.firstRow = firstRowAfter P (N j) (u j) a ∧
        B.endRow = lastRowAtOrBefore P (N j) (u j) b ∧ B.lowerRank < B.firstRow := by
  let T := max |a| |b|
  have hT : 0 ≤ T := (abs_nonneg a).trans (le_max_left _ _)
  let a₀ := v / 2
  let b₀ := v + 1
  have ha₀ : 0 < a₀ := half_pos hv
  have hI : a₀ ≤ b₀ := by dsimp [a₀, b₀]; linarith
  have hK : ∀ᶠ j in atTop, u j ∈ Icc a₀ b₀ :=
    hu (Icc_mem_nhds (half_lt_self hv) (lt_add_of_pos_right _ zero_lt_one))
  have h := hN.eventually (eventually_arcticRowTime_in_rank_range P ha₀ hI hT (k + m + 1))
  have hH := (tendsto_probe_scales P N hN u hv hu).2.1
  have hMesh := (tendsto_inv_atTop_zero.comp hH).eventually_lt_const
    (half_pos (sub_pos.mpr hab))
  filter_upwards [h, hK, hMesh] with j hj hU hGap
  change (probeTimeScale P (N j) (u j))⁻¹ < (b - a) / 2 at hGap
  have hU₀ : 0 < u j := ha₀.trans_le hU.1
  obtain ⟨ha, hRank, _⟩ := hj (u j) hU a (le_max_left _ _)
  obtain ⟨hb, _, hEnd⟩ := hj (u j) hU b (le_max_right _ _)
  let l := firstRowAfter P (N j) (u j) a
  let r := lastRowAtOrBefore P (N j) (u j) b
  have hl := arcticGridTime_firstRowAfter P (N j) hU₀ ha
  have hr := arcticGridTime_lastRowAtOrBefore P (N j) hU₀ hb
  have hSep : arcticGridTime P (N j) (u j) l < arcticGridTime P (N j) (u j) r := by
    exact hl.2.trans_lt ((by linarith only [hGap] :
      a + (probeTimeScale P (N j) (u j))⁻¹ < b - (probeTimeScale P (N j) (u j))⁻¹).trans hr.1)
  have hLR : l < r := (strictMono_arcticGridTime P (N j) hU₀).lt_iff_lt.mp hSep
  have hrN : r ≤ N j + 1 := by
    exact_mod_cast ((Nat.floor_le hb).trans_lt hEnd).le
  have hRank' : k + m + 1 < l := by
    unfold l firstRowAfter
    omega
  let B : Resampling.Block (N j + 1) m (r - l) :=
    { firstRank := k
      firstRow := l
      allPresent := by have := hRank'; omega
      lastRow_le := by omega }
  exact ⟨r - l, by omega, B, rfl, rfl, by change l + (r - l) = r; omega, hRank'⟩

end

end SixVertexJams.WindowLowerTail
