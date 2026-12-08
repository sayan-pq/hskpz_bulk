import SixVertexJams.ArcticCollarGeometry

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe RowBridge RowBridge.CollarCut
open scoped Topology

noncomputable section

/-- The exterior height conditions used in the collar comparison. -/
def arcticCollarOuterBox {n m d : ℕ} (P : Parameters) (B : Resampling.Block (n + 1) m d)
    (u M : ℝ) (D : Data m d (n + 1)) : Prop :=
  let A := arcticBlockIntercept P n u B.firstRow
  let Q := probeVerticalScale P n u
  let v := stepMean P.weights u
  (∀ j : Fin (m + 1), -M ≤ (((D.start j).val : ℝ) - A) / Q) ∧
  (∀ j : Fin (m + 1), -M ≤ (((D.finish j).val : ℝ) - (A + v * d)) / Q) ∧
  (∀ t : Fin (d + 1), rescaleColumn A v Q t (D.lower.height t) ≤ M)

theorem arcticCollar_partition_pos {N m d : ℕ} (W : Weights) (hW : W.admissible)
    (B : Resampling.Block N m d) (hTop : B.firstRank = 0) (J : CollarCut d) (σ : Configuration N) :
    0 < RowBridge.partition W 0 ((B.data (Configuration.pathCoordinatesEquiv N σ)).collar J) := by
  let D := B.data (Configuration.pathCoordinatesEquiv N σ)
  have hUp : D.upper = Wall.absent d := by simp [D, Resampling.Block.data, hTop, Wall.absent]
  apply (arcticBlock_partition_pos B W σ).trans_le
  unfold RowBridge.partition
  apply Finset.sum_le_sum
  intro x _
  rw [J.weight_eq_collar_mul_middle W 0 D hUp]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (J.middleWeight_le_one W hW 0 D x)
      (weight_nonneg W 0 (D.collar J) x)

set_option maxHeartbeats 4300000 in
private theorem exists_eventually_arcticCollar_normalizer_for_sequence (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {v a b : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v)) (hab : a < b)
    {m : ℕ} {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (B : ∀ i, Resampling.Block (N i + 1) m (d i)) (J : ∀ i, CollarCut (d i))
    (hTop : ∀ i, (B i).firstRank = 0) (M : ℝ)
    (ha : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).firstRow) atTop (𝓝 a))
    (hb : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).endRow) atTop (𝓝 b))
    (hGrid : ∀ i, ∀ t : Fin (d i + 1), (J i).left ≤ t → t ≤ (J i).right →
      (bridgeGrid (d i) t : ℝ) ∈ Icc (1 / 3) (2 / 3))
    (hRoomStart : ∀ i, 0 ≤ arcticBlockIntercept P (N i) (u i) (B i).firstRow +
        probeVerticalScale P (N i) (u i) * loweredEndpointTarget M (Fin.last m))
    (hRoomFinish : ∀ i, 0 ≤ arcticBlockIntercept P (N i) (u i) (B i).firstRow +
        stepMean P.weights (u i) * (d i : ℝ) +
        probeVerticalScale P (N i) (u i) * loweredEndpointTarget M (Fin.last m))
    (σ : ∀ i, Configuration (N i + 1))
    (hBox : ∀ i, arcticCollarOuterBox P (B i) (u i) M
      ((B i).data (Configuration.pathCoordinatesEquiv (N i + 1) (σ i)))) :
    ∃ κ > 0, ∀ᶠ i in atTop,
      let D := (B i).data (Configuration.pathCoordinatesEquiv (N i + 1) (σ i))
      κ ≤ RowBridge.partition P.weights 0 D / RowBridge.partition P.weights 0 (D.collar (J i)) := by
  let D (i : ℕ) := (B i).data (Configuration.pathCoordinatesEquiv (N i + 1) (σ i))
  let A (i : ℕ) := arcticBlockIntercept P (N i) (u i) (B i).firstRow
  let R (i : ℕ) := probeVerticalScale P (N i) (u i)
  let H (i : ℕ) := probeTimeScale P (N i) (u i)
  let S := Icc (v / 2) (2 * v)
  have huS : ∀ᶠ i in atTop, u i ∈ S := hU (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨hRtop, hHtop, _⟩ := tendsto_probe_scales P N hN u hv hU
  have hH (i : ℕ) : 0 < H i := probeTimeScale_pos P (N i) (hu i)
  have hDur : Tendsto (fun i => (d i : ℝ) / H i) atTop (𝓝 (b - a)) :=
    (hb.sub ha).congr (fun i => arcticBlockGridTime_duration P (B i) (u i))
  have hDtopR : Tendsto (fun i => (d i : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hHtop.const_mul_atTop (half_pos (sub_pos.mpr hab)))
    filter_upwards [hDur.eventually_const_lt (half_lt_self (sub_pos.mpr hab))] with i hi
    exact (le_div_iff₀ (hH i)).mp hi.le
  have hDtop : Tendsto d atTop atTop := tendsto_atTop.mpr fun M =>
    (hDtopR.eventually_ge_atTop (M : ℝ)).mono fun i hi => by exact_mod_cast hi
  have hScale := tendsto_probeBlockScale_div_probeVerticalScale P N d u u hu hu hv hU hU hDur
  have hMean := (hasDerivAt_stepMean P.weights hv).continuousAt.tendsto.comp hU
  have hDrift : Tendsto (fun i => stepMean P.weights (u i) / R i) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hMean.mul (tendsto_inv_atTop_zero.comp hRtop)
  have hSpos : S ⊆ Ioi 0 := fun _ hu => (half_pos hv).trans_le hu.1
  have ht := CollarCut.exists_eventually_collarAcceptance_lower_bound
    P.weights P.weights_admissible m isCompact_Icc hSpos d (fun i => N i + 1) D
    J A u R M hd hDtop hu huS (fun i => probeVerticalScale_pos P (N i) (hu i)) hRtop
    (Real.sqrt_pos.2 (mul_pos two_pos (sub_pos.mpr hab))) hScale hDrift
    (fun i => by simp [D, Resampling.Block.data, hTop, Wall.absent])
    (fun i => arcticCollar_partition_pos P.weights P.weights_admissible (B i) (hTop i) (J i) (σ i))
    (fun i => (hBox i).1) (fun i => (hBox i).2.1)
    hRoomStart hRoomFinish hGrid (fun i => (hBox i).2.2)
  exact ht

set_option maxHeartbeats 4800000 in
/-- Positive collar mean acceptance holds uniformly over all admissible
configuration exteriors in a given height box. -/
theorem exists_eventually_arcticCollar_normalizer (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {v a b : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v)) (hab : a < b)
    {m : ℕ} {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (B : ∀ i, Resampling.Block (N i + 1) m (d i)) (J : ∀ i, CollarCut (d i))
    (hTop : ∀ i, (B i).firstRank = 0) (M : ℝ)
    (ha : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).firstRow) atTop (𝓝 a))
    (hb : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).endRow) atTop (𝓝 b))
    (hGrid : ∀ᶠ i in atTop, ∀ t : Fin (d i + 1), (J i).left ≤ t → t ≤ (J i).right →
      (bridgeGrid (d i) t : ℝ) ∈ Icc (1 / 3) (2 / 3)) :
    ∃ κ > 0, ∀ᶠ i in atTop, ∀ σ : Configuration (N i + 1),
      let D := (B i).data (Configuration.pathCoordinatesEquiv (N i + 1) σ)
      arcticCollarOuterBox P (B i) (u i) M D →
      κ ≤ RowBridge.partition P.weights 0 D / RowBridge.partition P.weights 0 (D.collar (J i)) := by
  classical
  let S := Icc (v / 2) (2 * v)
  let T := max |a| |b| + 1
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hTa : |a| < T := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hTb : |b| < T := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have huS : ∀ᶠ i in atTop, u i ∈ S := hU (Icc_mem_nhds (by linarith) (by linarith))
  have hAs := (ha.abs.eventually_lt_const hTa)
  have hBs := (hb.abs.eventually_lt_const hTb)
  have hRoom := hN.eventually (eventually_arcticBlock_room P (c := loweredEndpointTarget M (Fin.last m))
    (half_pos hv) (show v / 2 ≤ 2 * v by linarith) hT₀)
  have hRoomBoth : ∀ᶠ i in atTop,
      0 ≤ arcticBlockIntercept P (N i) (u i) (B i).firstRow +
        probeVerticalScale P (N i) (u i) * loweredEndpointTarget M (Fin.last m) ∧
      0 ≤ arcticBlockIntercept P (N i) (u i) (B i).firstRow + stepMean P.weights (u i) * (d i : ℝ) +
        probeVerticalScale P (N i) (u i) * loweredEndpointTarget M (Fin.last m) := by
    filter_upwards [hRoom, huS, hAs, hBs] with i hi hui hai hbi
    rw [arcticBlockIntercept_endRow P (B i) (u i)]
    exact ⟨hi (u i) hui _ hai.le, hi (u i) hui _ hbi.le⟩
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (hGrid.and hRoomBoth)
  let Box (i : ℕ) (σ : Configuration (N i + 1)) :=
    arcticCollarOuterBox P (B i) (u i) M ((B i).data (Configuration.pathCoordinatesEquiv (N i + 1) σ))
  let acc (i : ℕ) (σ : Configuration (N i + 1)) :=
    let D := (B i).data (Configuration.pathCoordinatesEquiv (N i + 1) σ)
    RowBridge.partition P.weights 0 D / RowBridge.partition P.weights 0 (D.collar (J i))
  change ∃ κ > 0, ∀ᶠ i in atTop, ∀ σ, Box i σ → κ ≤ acc i σ
  by_contra! hBad
  have hPick (j : ℕ) : ∃ i ≥ j + i₀, ∃ σ, Box i σ ∧ acc i σ < (j + 1 : ℝ)⁻¹ := by
    have hj : (0 : ℝ) < (j + 1 : ℝ)⁻¹ := by positivity
    have hb' := not_eventually.mp (hBad ((j + 1 : ℝ)⁻¹) hj)
    obtain ⟨i, hi, hNo⟩ := frequently_atTop.mp hb' (j + i₀)
    push_neg at hNo
    exact ⟨i, hi, hNo⟩
  choose f hf σ hσ using hPick
  have hfTop : Tendsto f atTop atTop := tendsto_atTop_mono (fun j => (Nat.le_add_right j i₀).trans (hf j)) tendsto_id
  have hLarge (j : ℕ) : i₀ ≤ f j := by have := hf j; omega
  obtain ⟨κ, hκ, hκe⟩ := exists_eventually_arcticCollar_normalizer_for_sequence
    P (hN.comp hfTop) (fun i => hu (f i)) hv (hU.comp hfTop) hab (fun i => hd (f i))
    (fun i => B (f i)) (fun i => J (f i)) (fun i => hTop (f i)) M
    (ha.comp hfTop) (hb.comp hfTop) (fun i => (hi₀ (f i) (hLarge i)).1)
    (fun i => (hi₀ (f i) (hLarge i)).2.1) (fun i => (hi₀ (f i) (hLarge i)).2.2)
    σ (fun i => (hσ i).1)
  have hZ : Tendsto (fun j : ℕ => ((j + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hContra : ∀ᶠ _j : ℕ in atTop, False := by
    filter_upwards [hκe, hZ.eventually_lt_const hκ] with j hj hJ
    exact (not_lt_of_ge hj) ((hσ j).2.trans hJ)
  exact hContra.exists.elim (fun _ h => h)

end

end SixVertexJams.WindowLowerTail
