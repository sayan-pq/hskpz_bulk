import SixVertexJams.ArcticProbeMeanVariance
import SixVertexJams.ProbeWindowComparison

/-!
# Lattice windows and normalization along an arctic subsequence
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Spectral
open scoped Topology

noncomputable section

private theorem tendsto_size_real {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => (N j + 1 : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hN)

theorem tendsto_probeCubeRoot {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => (N j + 1 : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp (tendsto_size_real hN)

theorem tendsto_probeNormalizationExponent (P : Parameters) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {u : ℕ → ℝ} (hU : ∀ j, 0 < u j) {v r : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) (hr : 0 < r) :
    Tendsto (fun j => probeNormalizationExponent P (N j) (u j)
      (continuumProbeTilt P (N j) (u j) r) (arcticProbeAnchor P (N j) (hU j)).val)
      atTop (𝓝 (-r ^ 3 / 3)) := by
  let a := v / 2
  let b := v + 1
  have ha : 0 < a := half_pos hv
  have hab : a ≤ b := by dsimp [a, b]; linarith
  obtain ⟨Q₀, C, _, _, hB⟩ := probeNormalizationExponent_uniform_scaling P ha hab hr
  have hU' : ∀ᶠ j in atTop, u j ∈ Icc a b := hu (Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))
  have hSize := tendsto_probeCubeRoot hN
  have hC : Tendsto (fun j => C / (N j + 1 : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hSize).const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hU', hSize.eventually_ge_atTop Q₀, hC.eventually_lt_const hε] with j hj hQ he
  rw [Real.dist_eq, neg_div, sub_neg_eq_add]
  have ha := arcticProbeAnchor_offset_mem P (N j) (hU j)
  simp only [probeRowCenter, Nat.cast_add, Nat.cast_one] at ha
  have h := hB (N j) (u j) hj hQ (arcticProbeAnchor P (N j) (hU j)) ha.1 ha.2
  exact h.trans_lt he

theorem eventually_arcticProbe_inside (P : Parameters) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {u : ℕ → ℝ} {v : ℝ} (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) (T : ℝ) :
    ∀ᶠ j in atTop,
      0 < probeRowCenter P (N j) (u j) - probeTimeScale P (N j) (u j) * T ∧
      probeRowCenter P (N j) (u j) + probeTimeScale P (N j) (u j) * T < N j ∧
      (probeTimeScale P (N j) (u j))⁻¹ ≤ 1 := by
  let J (j : ℕ) : ℝ := N j + 1
  let y := curveHeightAtTilt P
  let H (j : ℕ) := probeTimeScale P (N j) (u j)
  have hJ : Tendsto J atTop atTop := tendsto_size_real hN
  have hY := (analyticAt_curveHeightAtTilt P hv).continuousAt.tendsto.comp hu
  have hy := curveHeightAtTilt_mem_unit P hv
  obtain ⟨_, hH, hHj⟩ := tendsto_probe_scales P N hN u hv hu
  have hT : Tendsto (fun j => H j / J j * T) atTop (𝓝 0) := by
    simpa only [J, H, Nat.cast_add, Nat.cast_one, zero_mul] using hHj.mul_const T
  have hLeft : Tendsto (fun j => y (u j) - H j / J j * T) atTop (𝓝 (y v)) := by
    simpa using hY.sub hT
  have hRight : Tendsto (fun j => y (u j) + H j / J j * T + (J j)⁻¹) atTop (𝓝 (y v)) := by
    simpa using (hY.add hT).add (tendsto_inv_atTop_zero.comp hJ)
  have hMesh := (tendsto_inv_atTop_zero.comp hH).eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hLeft.eventually_const_lt hy.1, hRight.eventually_lt_const hy.2, hMesh] with j hL hR hM
  have hJp : 0 < J j := by dsimp [J]; positivity
  have hCenter : probeRowCenter P (N j) (u j) = J j * y (u j) := by
    simp [probeRowCenter, J, y]
  have hl := mul_pos hJp hL
  have hr := mul_lt_mul_of_pos_left hR hJp
  have hCancel : J j * (H j / J j * T) = H j * T := by field_simp
  rw [mul_sub, hCancel] at hl
  rw [mul_add, mul_add, hCancel, mul_inv_cancel₀ hJp.ne', mul_one] at hr
  rw [hCenter]
  refine ⟨hl, ?_, hM⟩
  change J j * y (u j) + H j * T < N j
  dsimp only [J] at hr
  linarith only [hr]

theorem probeWindowCuts_nonempty_of_anchor (P : Parameters) (n : ℕ) {u T : ℝ}
    (hu : 0 < u) (hT : (probeTimeScale P n u)⁻¹ ≤ T) :
    (probeWindowCuts n (probeTimeScale P n u) (probeRowCenter P n u) T).Nonempty := by
  let a := arcticProbeAnchor P n hu
  refine ⟨a, mem_probeWindowCuts.mpr ?_⟩
  have hH := probeTimeScale_pos P n hu
  have ha := arcticProbeAnchor_offset_mem P n hu
  unfold probeGridTime
  rw [abs_div, abs_of_pos hH, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp ha.1)), neg_sub]
  exact (div_le_div_of_nonneg_right ha.2 hH.le).trans (by simpa only [one_div] using hT)

open Classical in
theorem probeWindowCuts_compl_nonempty_of_center (P : Parameters) (n : ℕ) {u T : ℝ}
    (hu : 0 < u) (hT : 0 < probeRowCenter P n u - probeTimeScale P n u * T) :
    (probeWindowCuts n (probeTimeScale P n u) (probeRowCenter P n u) T)ᶜ.Nonempty := by
  refine ⟨0, Finset.mem_compl.mpr (fun h => ?_)⟩
  have hH := probeTimeScale_pos P n hu
  have h := (abs_le.mp (mem_probeWindowCuts.mp h)).1
  simp only [probeGridTime, Fin.val_zero, Nat.cast_zero, zero_sub] at h
  have h' := (le_div_iff₀ hH).mp h
  nlinarith only [h', hT]

end

end SixVertexJams.Probe
