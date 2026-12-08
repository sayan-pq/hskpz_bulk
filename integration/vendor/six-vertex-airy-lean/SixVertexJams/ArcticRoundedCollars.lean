import SixVertexJams.ArcticCollarGeometry

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe RowBridge
open scoped Topology

noncomputable section

theorem arcticBlock_bridgeGrid_eq {n m d : ℕ} (P : Parameters)
    (B : Resampling.Block (n + 1) m d) {u : ℝ} (hu : 0 < u) (hd : 0 < d) (t : Fin (d + 1)) :
    (bridgeGrid d t : ℝ) =
      (arcticGridTime P n u (B.absRow t) - arcticGridTime P n u B.firstRow) /
      (arcticGridTime P n u B.endRow - arcticGridTime P n u B.firstRow) := by
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hT := (probeTimeScale_pos P n hu).ne'
  rw [arcticBlockGridTime_duration]
  unfold arcticGridTime probeGridTime Resampling.Block.absRow
  change (t.val : ℝ) / d = _
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1400000 in
theorem eventually_exists_arcticRoundedCollar (P : Parameters) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} {v T : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) (hT : 0 < T) (m : ℕ) :
    ∀ᶠ i in atTop, ∃ d > 0, ∃ B : Resampling.Block (N i + 1) m d, ∃ J : CollarCut d,
      B.firstRank = 0 ∧ B.lowerRank < B.firstRow ∧
      B.firstRow = firstRowAfter P (N i) (u i) (-(4 * T)) ∧
      B.endRow = lastRowAtOrBefore P (N i) (u i) (4 * T) ∧
      B.absRow J.left = firstRowAfter P (N i) (u i) (-T) ∧
      B.absRow J.right = lastRowAtOrBefore P (N i) (u i) T ∧ 0 < J.middleLength := by
  have hOuter : -(4 * T) < 4 * T := by linarith only [hT]
  have hInner : -T < T := by linarith only [hT]
  have huPos := hu.eventually_const_lt hv
  have hH := (tendsto_probe_scales P N hN u hv hu).2.1
  have hInv := (tendsto_inv_atTop_zero.comp hH).eventually_lt_const hT
  have hV : v / 2 ≤ 2 * v := by linarith only [hv]
  have huS : ∀ᶠ i in atTop, u i ∈ Icc (v / 2) (2 * v) := hu (Icc_mem_nhds (by linarith) (by linarith))
  have hRows := hN.eventually (eventually_arcticRowTime_in_rank_range P (half_pos hv) hV
    (show 0 ≤ 4 * T by positivity) 0)
  filter_upwards [eventually_exists_arcticRoundedBlock P hN hv hu hOuter 0 m,
    eventually_exists_arcticRoundedBlock P hN hv hu hInner 0 m, huPos, hInv, hRows, huS]
    with i hi₀ hi₁ hiP hiM hiR hiS
  change (probeTimeScale P (N i) (u i))⁻¹ < T at hiM
  obtain ⟨d, hd, B, hTop, hL, hR, hPresent⟩ := hi₀
  obtain ⟨d', hd', B', -, hL', hR', -⟩ := hi₁
  have hRow (t : ℝ) (ht : |t| ≤ 4 * T) : 0 ≤ arcticRowTime P (N i) (u i) t :=
    (hiR (u i) hiS t ht).1
  have hTl : |-(4 * T)| ≤ 4 * T := by rw [abs_neg, abs_of_pos (by positivity)]
  have hTr : |4 * T| ≤ 4 * T := by rw [abs_of_pos (by positivity)]
  have hTL : |-T| ≤ 4 * T := by rw [abs_neg, abs_of_pos hT]; linarith only [hT]
  have hTR : |T| ≤ 4 * T := by rw [abs_of_pos hT]; linarith only [hT]
  have hl := arcticGridTime_firstRowAfter P (N i) hiP (hRow (-(4 * T)) hTl)
  have hr := arcticGridTime_lastRowAtOrBefore P (N i) hiP (hRow (4 * T) hTr)
  have hl' := arcticGridTime_firstRowAfter P (N i) hiP (hRow (-T) hTL)
  have hr' := arcticGridTime_lastRowAtOrBefore P (N i) hiP (hRow T hTR)
  let g := arcticGridTime P (N i) (u i)
  have hleft : g B.firstRow < g B'.firstRow := by
    rw [hL, hL']
    exact hl.2.trans_lt ((show -(4 * T) + (probeTimeScale P (N i) (u i))⁻¹ < -T by linarith only [hiM, hT]).trans hl'.1)
  have hright : g B'.endRow < g B.endRow := by
    rw [hR, hR']
    exact hr'.2.trans_lt ((show T < 4 * T - (probeTimeScale P (N i) (u i))⁻¹ by linarith only [hiM, hT]).trans hr.1)
  have hClock := strictMono_arcticGridTime P (N i) hiP
  have hLL := hClock.lt_iff_lt.mp hleft
  have hRR := hClock.lt_iff_lt.mp hright
  have hLR : B'.firstRow < B'.endRow := by unfold Resampling.Block.endRow; omega
  have hB : B.endRow = B.firstRow + d := rfl
  let L : Fin (d + 1) := ⟨B'.firstRow - B.firstRow, by omega⟩
  let R : Fin (d + 1) := ⟨B'.endRow - B.firstRow, by omega⟩
  have hLR' : L.val < R.val := by dsimp only [L, R]; omega
  let J : CollarCut d := ⟨L, R, hLR'.le⟩
  refine ⟨d, hd, B, J, hTop, hPresent, hL, hR, ?_, ?_, ?_⟩
  · change B.firstRow + (B'.firstRow - B.firstRow) = _
    rw [Nat.add_sub_of_le hLL.le, hL']
  · change B.firstRow + (B'.endRow - B.firstRow) = _
    rw [Nat.add_sub_of_le (hLL.trans hLR).le, hR']
  · change 0 < R.val - L.val
    omega

set_option maxHeartbeats 1100000 in
theorem eventually_arcticCollar_grid {N d : ℕ → ℕ} (P : Parameters) {u : ℕ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) {m : ℕ}
    (B : ∀ i, Resampling.Block (N i + 1) m (d i)) (J : ∀ i, CollarCut (d i))
    (ha : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).firstRow) atTop (𝓝 (-(4 * T))))
    (hb : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).endRow) atTop (𝓝 (4 * T)))
    (hc : Tendsto (fun i => arcticGridTime P (N i) (u i) ((B i).absRow (J i).left)) atTop (𝓝 (-T)))
    (he : Tendsto (fun i => arcticGridTime P (N i) (u i) ((B i).absRow (J i).right)) atTop (𝓝 T)) :
    ∀ᶠ i in atTop, ∀ t : Fin (d i + 1), (J i).left ≤ t → t ≤ (J i).right →
      (bridgeGrid (d i) t : ℝ) ∈ Icc (1 / 3) (2 / 3) := by
  have hDen : (4 * T - -(4 * T)) ≠ 0 := by linarith only [hT]
  have hL : Tendsto (fun i => (bridgeGrid (d i) (J i).left : ℝ)) atTop (𝓝 (3 / 8)) := by
    have h := (hc.sub ha).div (hb.sub ha) hDen
    have heq : (-T - -(4 * T)) / (4 * T - -(4 * T)) = (3 / 8 : ℝ) := by field_simp; ring
    rw [heq] at h
    exact h.congr (fun i => (arcticBlock_bridgeGrid_eq P (B i) (hu i) (hd i) (J i).left).symm)
  have hR : Tendsto (fun i => (bridgeGrid (d i) (J i).right : ℝ)) atTop (𝓝 (5 / 8)) := by
    have h := (he.sub ha).div (hb.sub ha) hDen
    have heq : (T - -(4 * T)) / (4 * T - -(4 * T)) = (5 / 8 : ℝ) := by field_simp; ring
    rw [heq] at h
    exact h.congr (fun i => (arcticBlock_bridgeGrid_eq P (B i) (hu i) (hd i) (J i).right).symm)
  filter_upwards [hL.eventually_const_lt (by norm_num : (1 / 3 : ℝ) < 3 / 8),
    hR.eventually_lt_const (by norm_num : (5 / 8 : ℝ) < 2 / 3)] with i hiL hiR
  intro t hl hr
  have hMono : Monotone (fun s : Fin (d i + 1) => (bridgeGrid (d i) s : ℝ)) := by
    intro l r h
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
  exact ⟨hiL.le.trans (hMono hl), (hMono hr).trans hiR.le⟩

end

end SixVertexJams.WindowLowerTail
