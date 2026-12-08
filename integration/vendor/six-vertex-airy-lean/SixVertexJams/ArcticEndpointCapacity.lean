import SixVertexJams.ArcticEndpointBounds
import SixVertexJams.ArcticUniformScales

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe RowBridge
open scoped Topology

noncomputable section

theorem exists_arcticAbscissa_compact_margin (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) :
    ∃ δ > 0, ∀ u ∈ Icc u₀ u₁, 2 * δ ≤ curveAbscissaAtTilt P u ∧
      curveAbscissaAtTilt P u ≤ 1 - 2 * δ := by
  let a := curveAbscissaAtTilt P
  have hC : ContinuousOn a (Icc u₀ u₁) := fun u hu =>
    (analyticAt_curveAbscissaAtTilt P (hu₀.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨l, hl, hL⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hC
  obtain ⟨r, hr, hR⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU) hC
  have hl' := curveAtTilt_ranges P (hu₀.trans_le hl.1)
  have hr' := curveAtTilt_ranges P (hu₀.trans_le hr.1)
  let δ := min (a l) (1 - a r) / 2
  have hδ : 0 < δ := half_pos (lt_min (hl'.1.trans hl'.2.1) (sub_pos.mpr hr'.2.2))
  refine ⟨δ, hδ, ?_⟩
  intro u hu
  change 2 * δ ≤ a u ∧ a u ≤ 1 - 2 * δ
  constructor
  · calc
      2 * δ = min (a l) (1 - a r) := by dsimp [δ]; ring
      _ ≤ a l := min_le_left _ _
      _ ≤ a u := hL hu
  · have h : a u ≤ a r := hR hu
    dsimp only [δ]
    linarith only [h, min_le_right (a l) (1 - a r)]

set_option maxHeartbeats 1500000 in
/-- Bounded arctic endpoints have enough column capacity for the free
comparison bridges. Their raw slopes stay in a fixed positive interval. -/
theorem eventually_arcticBlock_capacity (P : Parameters) {u₀ u₁ α β : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hα : 0 < α)
    (hspeed : ∀ u ∈ Icc u₀ u₁, 2 * α ≤ stepMean P.weights u ∧ stepMean P.weights u + α ≤ β)
    {S T M L : ℝ} (hS : 0 < S) (hT : 0 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁, ∀ {d : ℕ} (B : Resampling.Block (n + 1) m d),
      S ≤ (d : ℝ) / probeTimeScale P n u →
      |arcticGridTime P n u B.firstRow| ≤ T → |arcticGridTime P n u B.endRow| ≤ T →
      ∀ q : ℕ, (q : ℝ) ≤ L * Real.sqrt d →
      ∀ (σ : Configuration (n + 1)) (j : Fin (m + 1)),
        |arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u B.firstRow)| ≤ M →
        |arcticEnsemble P σ u (B.absRank j) (arcticGridTime P n u B.endRow)| ≤ M →
        let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
        chordSlope D j ∈ Icc α β ∧ m * q ≤ (D.start j).val ∧ (D.finish j).val + m * q < n + 1 := by
  obtain ⟨δ, hδ, hA⟩ := exists_arcticAbscissa_compact_margin P hu₀ hU
  have hβ : 0 < β := by
    have h := hspeed u₀ (left_mem_Icc.mpr hU)
    linarith only [h.1, h.2, hα]
  let c := β * T + M + (m : ℝ) * L * (2 * T) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let e := min (δ / c) (α * S / (2 * M + 1))
  have he : 0 < e := lt_min (div_pos hδ hc) (div_pos (mul_pos hα hS) (by positivity))
  have he₁ : e * c ≤ δ := (le_div_iff₀ hc).1 (min_le_left _ _)
  have he₂ : e * (2 * M + 1) ≤ α * S := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  filter_upwards [eventually_arctic_small_scales P hu₀ hU he,
    (tendsto_inv_atTop_zero.comp hN).eventually_lt_const he] with n hn hInv
  intro u hu d B hDur hFirst hLast q hq σ j hLeft hRight
  let D := B.data (Configuration.pathCoordinatesEquiv (n + 1) σ)
  let Q := probeVerticalScale P n u
  let H := probeTimeScale P n u
  let N := (n + 1 : ℝ)
  let v := stepMean P.weights u
  let a := curveAbscissaAtTilt P u
  let l := arcticGridTime P n u B.firstRow
  let r := arcticGridTime P n u B.endRow
  let x := arcticEnsemble P σ u (B.absRank j) l
  let y := arcticEnsemble P σ u (B.absRank j) r
  have huPos := hu₀.trans_le hu.1
  have hQ := probeVerticalScale_pos P n huPos
  have hH := probeTimeScale_pos P n huPos
  have hN₀ : 0 < N := by dsimp [N]; positivity
  change N⁻¹ < e at hInv
  have hEN : 1 ≤ e * N := by
    have h := (div_le_iff₀ hN₀).1 (show 1 / N ≤ e by simpa [one_div] using hInv.le)
    exact h
  obtain ⟨htN, hqN, hqH, -, -⟩ := hn u hu
  obtain ⟨hvLo, hvHi⟩ := hspeed u hu
  have hv₀ : 0 ≤ v := by change _ ≤ v at hvLo; linarith only [hvLo, hα]
  have hvB : v ≤ β := by change v + _ ≤ _ at hvHi; linarith only [hvHi, hα]
  have hd' : 0 < (d : ℝ) := (div_pos_iff_of_pos_right hH).1 (hS.trans_le hDur)
  have hd : 0 < d := by exact_mod_cast hd'
  have hDur' : S * H ≤ (d : ℝ) := (le_div_iff₀ hH).mp hDur
  have hLength : (d : ℝ) ≤ 2 * T * H := by
    apply (div_le_iff₀ hH).mp
    rw [← arcticBlockGridTime_duration P B u]
    linarith only [(abs_le.mp hFirst).1, (abs_le.mp hLast).2]
  have hSq : Real.sqrt d ≤ (d : ℝ) := by
    calc
      _ ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt
        (le_self_pow₀ (by exact_mod_cast hd : (1 : ℝ) ≤ d) (by decide : (2 : ℕ) ≠ 0))
      _ = (d : ℝ) := Real.sqrt_sq (Nat.cast_nonneg d)
  have hq' : (q : ℝ) ≤ L * (2 * T * H) := hq.trans
    (mul_le_mul_of_nonneg_left (hSq.trans hLength) hL)
  have hHN : H ≤ e * N := (div_le_iff₀ hN₀).mp htN.le
  have hQN : Q ≤ e * N := (div_le_iff₀ hN₀).mp hqN.le
  have hQH : Q ≤ e * H := (div_le_iff₀ hH).mp hqH.le
  have hxy : |y - x| ≤ 2 * M := by
    linarith only [abs_sub_le y 0 x, show |y| ≤ M from hRight, show |x| ≤ M from hLeft,
      show |y - (0 : ℝ)| = |y| by rw [sub_zero], show |(0 : ℝ) - x| = |x| by simp]
  have hShift : |Q / (d : ℝ) * (y - x)| ≤ α := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hQ.le hd'.le), div_mul_eq_mul_div]
    apply (div_le_iff₀ hd').2
    calc
      _ ≤ Q * (2 * M) := mul_le_mul_of_nonneg_left hxy hQ.le
      _ ≤ (e * H) * (2 * M) := mul_le_mul_of_nonneg_right hQH (by positivity)
      _ ≤ H * (α * S) := by
        have he' : e * (2 * M) ≤ α * S := by linarith only [he₂, he]
        convert mul_le_mul_of_nonneg_left he' hH.le using 1
        ring
      _ ≤ α * d := by
        rw [← mul_assoc, mul_comm H α, mul_assoc, mul_comm H S]
        exact mul_le_mul_of_nonneg_left hDur' hα.le
  have hSlopes : chordSlope D j ∈ Icc α β := by
    rw [arcticBlock_chordSlope_eq P B σ huPos hd j]
    change v + _ * (y - x) ∈ Icc α β
    rcases abs_le.mp hShift with ⟨hL', hR'⟩
    exact ⟨by change _ ≤ v at hvLo; linarith only [hL', hvLo],
      by change v + _ ≤ _ at hvHi; linarith only [hR', hvHi]⟩
  have hError (s z : ℝ) (hs : |s| ≤ T) (hz : |z| ≤ M) :
      |v * (H * s) + Q * z| + (m : ℝ) * q + 1 ≤ δ * N := by
    have hFront : |v * (H * s)| ≤ (β * T) * (e * N) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv₀, abs_of_pos hH]
      calc
        _ ≤ β * (H * T) := mul_le_mul hvB (mul_le_mul_of_nonneg_left hs hH.le)
          (mul_nonneg hH.le (abs_nonneg _)) hβ.le
        _ ≤ (β * T) * (e * N) := by
          convert mul_le_mul_of_nonneg_left hHN (mul_nonneg hβ.le hT) using 1
          ring
    have hSide : |Q * z| ≤ M * (e * N) := by
      rw [abs_mul, abs_of_pos hQ, mul_comm M]
      exact mul_le_mul hQN hz (abs_nonneg _) (mul_nonneg he.le hN₀.le)
    have hCap : (m : ℝ) * q ≤ ((m : ℝ) * L * (2 * T)) * (e * N) := by
      calc
        _ ≤ (m : ℝ) * (L * (2 * T * H)) := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _)
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left hHN
            (show 0 ≤ (m : ℝ) * L * (2 * T) by positivity) using 1
          ring
    have hSum : |v * (H * s) + Q * z| + (m : ℝ) * q + 1 ≤ c * (e * N) := by
      dsimp only [c]
      linarith only [abs_add_le (v * (H * s)) (Q * z), hFront, hSide, hCap, hEN]
    exact hSum.trans (by
      rw [mul_left_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he₁ hN₀.le)
  have hLeftCol := arcticBlock_column_eq P B σ huPos j (0 : Fin (d + 1))
  have hRightCol := arcticBlock_column_eq P B σ huPos j (Fin.last d)
  simp only [Resampling.Block.absRow, Fin.val_zero, Nat.add_zero, Fin.val_last] at hLeftCol hRightCol
  rw [add_assoc] at hLeftCol hRightCol
  change (column 0 (D.start j) : ℝ) + 1 = N * a + (v * (H * l) + Q * x) at hLeftCol
  change (column 0 (D.finish j) : ℝ) + 1 = N * a + (v * (H * r) + Q * y) at hRightCol
  have hAlo := mul_le_mul_of_nonneg_left (hA u hu).1 hN₀.le
  have hAhi := mul_le_mul_of_nonneg_left (hA u hu).2 hN₀.le
  have hCL := hError l x hFirst hLeft
  have hCR := hError r y hLast hRight
  have hmargin := mul_pos hδ hN₀
  refine ⟨hSlopes, ?_, ?_⟩
  · have h := neg_le_abs (v * (H * l) + Q * x)
    simp only [RowBridge.column, zero_add, Int.cast_natCast] at hLeftCol
    have : (m : ℝ) * (q : ℝ) ≤ ((D.start j).val : ℝ) := by
      change N * (2 * δ) ≤ N * a at hAlo
      linarith only [hLeftCol, hAlo, hCL, h, hmargin]
    exact_mod_cast this
  · have h := le_abs_self (v * (H * r) + Q * y)
    simp only [RowBridge.column, zero_add, Int.cast_natCast] at hRightCol
    have : ((D.finish j).val : ℝ) + (m : ℝ) * (q : ℝ) < N := by
      change N * a ≤ N * (1 - 2 * δ) at hAhi
      linarith only [hRightCol, hAhi, hCR, h, hmargin]
    change ((D.finish j).val : ℝ) + (m : ℝ) * (q : ℝ) < (n : ℝ) + 1 at this
    exact_mod_cast this

end

end SixVertexJams.WindowLowerTail
