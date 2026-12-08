import SixVertexJams.ArcticRoundedBlocks
import SixVertexJams.ArcticUniformScales

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe
open scoped Topology

noncomputable section

/-- An inward-rounded block and a lattice midpoint in its central
third, uniformly in the compact positive tilt interval. -/
theorem eventually_exists_arctic_witness_block (P : Parameters) {u₀ u₁ a b : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hab : a < b) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      ∃ d ≥ 3, ∃ B : Resampling.Block (n + 1) m d, ∃ t₀ : Fin (d + 1),
        let x := arcticGridTime P n u B.firstRow
        let y := arcticGridTime P n u B.endRow
        B.firstRank = 0 ∧ B.lowerRank < B.firstRow ∧
        (∀ t : Fin (d + 1), arcticGridTime P n u (B.absRow t) ∈ Icc a b) ∧
        (b - a) / 2 ≤ y - x ∧
        (t₀.val : ℝ) / d ∈ Icc (1 / 3) (2 / 3) := by
  let T := max |a| |b|
  have hT : 0 ≤ T := (abs_nonneg a).trans (le_max_left _ _)
  let e := (b - a) / 8
  have he : 0 < e := div_pos (sub_pos.mpr hab) (by norm_num)
  filter_upwards [eventually_arcticRowTime_in_rank_range P hu₀ hU hT (m + 1),
    eventually_arctic_small_scales P hu₀ hU he] with n hn hs
  intro u hu
  have huPos := hu₀.trans_le hu.1
  obtain ⟨hr₀, -, _⟩ := hn u hu a (le_max_left _ _)
  obtain ⟨hr₁, -, hEnd⟩ := hn u hu b (le_max_right _ _)
  have hRank := (hn u hu a (le_max_left _ _)).2.1
  let H := probeTimeScale P n u
  have hH := probeTimeScale_pos P n huPos
  have hInv : H⁻¹ < e := by
    have h := hs u hu
    rw [← one_div]
    exact (div_le_div_of_nonneg_right h.2.2.2.1 hH.le).trans_lt h.2.2.1
  let L := firstRowAfter P n u a
  let R := lastRowAtOrBefore P n u b
  let x := arcticGridTime P n u L
  let y := arcticGridTime P n u R
  have hx := arcticGridTime_firstRowAfter P n huPos hr₀
  have hy := arcticGridTime_lastRowAtOrBefore P n huPos hr₁
  have hx₀ : a < x := hx.1
  have hx₁ : x ≤ a + H⁻¹ := hx.2
  have hy₀ : b - H⁻¹ < y := hy.1
  have hy₁ : y ≤ b := hy.2
  have hSpan : (b - a) / 2 ≤ y - x := by dsimp [e] at hInv; linarith only [hx₁, hy₀, hInv, hab]
  have hxy : x < y := by linarith only [hSpan, hab]
  have hClock := strictMono_arcticGridTime P n huPos
  have hLR : L < R := hClock.lt_iff_lt.mp hxy
  have hR : R ≤ n + 1 := by
    exact_mod_cast ((Nat.floor_le hr₁).trans_lt hEnd).le
  have hRank' : m + 1 < L := by unfold L firstRowAfter; omega
  let d := R - L
  let B : Resampling.Block (n + 1) m d :=
    { firstRank := 0
      firstRow := L
      allPresent := by omega
      lastRow_le := by dsimp [d]; omega }
  have hEndR : B.endRow = R := by change L + d = R; dsimp [d]; omega
  have hDur := arcticBlockGridTime_duration P B u
  rw [hEndR] at hDur
  change y - x = (d : ℝ) / H at hDur
  have hd : 3 ≤ d := by
    have hInv' := mul_lt_mul_of_pos_right hInv hH
    rw [inv_mul_cancel₀ hH.ne'] at hInv'
    have hD := (le_div_iff₀ hH).mp (hSpan.trans_eq hDur)
    have : (3 : ℝ) ≤ d := by dsimp only [e] at hInv'; nlinarith only [hInv', hD]
    exact_mod_cast this
  let t₀ : Fin (d + 1) := ⟨d / 2, by omega⟩
  refine ⟨d, hd, B, t₀, rfl, ?_, ?_, ?_, ?_⟩
  · simpa [B, Resampling.Block.lowerRank, Resampling.Block.lastRank] using hRank'
  · intro t
    have hLo : B.firstRow ≤ B.absRow t := by unfold Resampling.Block.absRow; omega
    have hHi : B.absRow t ≤ B.endRow := by
      unfold Resampling.Block.absRow Resampling.Block.endRow
      have := t.isLt
      omega
    rw [hEndR] at hHi
    exact ⟨hx₀.le.trans (hClock.monotone hLo), (hClock.monotone hHi).trans hy₁⟩
  · simpa only [hEndR] using hSpan
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    refine ⟨(le_div_iff₀ hd').2 ?_, (div_le_iff₀ hd').2 ?_⟩
    · have h : (d : ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show d ≤ 3 * (d / 2) by omega)
      change 1 / 3 * (d : ℝ) ≤ ((d / 2 : ℕ) : ℝ)
      linarith only [h]
    · have h : 3 * ((d / 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
        exact_mod_cast (show 3 * (d / 2) ≤ 2 * d by omega)
      change ((d / 2 : ℕ) : ℝ) ≤ 2 / 3 * (d : ℝ)
      linarith only [h]

end

end SixVertexJams.WindowLowerTail
