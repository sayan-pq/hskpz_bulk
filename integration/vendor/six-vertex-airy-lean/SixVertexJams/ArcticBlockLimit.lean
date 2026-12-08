import SixVertexJams.ArcticBlockGeometry
import SixVertexJams.RowBridgeBlockLimit
import SixVertexJams.ArcticProbeMeanVariance

namespace SixVertexJams.WindowLowerTail

open Set Filter MeasureTheory Spectral Probe Brownian LineEnsemble RowBridge
open scoped Topology

noncomputable section

theorem arcticBlock_partition_pos {N m d : ℕ} (B : Resampling.Block N m d) (W : Weights)
    (σ : Configuration N) : 0 < RowBridge.partition W 0 (B.data (Configuration.pathCoordinatesEquiv N σ)) := by
  let P := Configuration.pathCoordinatesEquiv N σ
  exact partition_pos_iff_feasible.mpr
    ⟨B.extract P, (B.compatible_iff_allowed P _).mp (B.extract_compatible rfl)⟩

theorem arcticBlock_start_le_finish {N m d : ℕ} (B : Resampling.Block N m d)
    (σ : Configuration N) (j : Fin (m + 1)) :
    (B.data (Configuration.pathCoordinatesEquiv N σ)).start j ≤
      (B.data (Configuration.pathCoordinatesEquiv N σ)).finish j := by
  let P := Configuration.pathCoordinatesEquiv N σ
  let x := B.extract P
  have h := B.extract_compatible (P := P) (Q := P) rfl
  have hm : Monotone (fun t => x (j, t)) :=
    Fin.monotone_iff_le_succ.mpr fun t => h.step j t
  exact hm (Fin.zero_le (Fin.last d))

/-- Continuity of restricting one rank to a varying finite interval
and transporting it back to the unit interval. -/
theorem continuous_rank_at_interval (k : ℕ) :
    Continuous (fun q : (ℝ × ℝ) × Ensemble => (q.2 k).comp (physicalTime q.1.1 q.1.2)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ((ℝ × ℝ) × Ensemble) × UnitTime =>
    (q.1.2 k) (q.1.1.1 + (q.1.1.2 - q.1.1.1) * (q.2 : ℝ)))
  fun_prop

theorem tendsto_rank_at_interval {L : Ensemble} {Ls : ℕ → Ensemble}
    (hL : Tendsto Ls atTop (𝓝 L)) (k : ℕ) {a b : ℝ} {as bs : ℕ → ℝ}
    (ha : Tendsto as atTop (𝓝 a)) (hb : Tendsto bs atTop (𝓝 b)) :
    Tendsto (fun i => (Ls i k).comp (physicalTime (as i) (bs i))) atTop
      (𝓝 ((L k).comp (physicalTime a b))) :=
  (continuous_rank_at_interval k).continuousAt.tendsto.comp ((ha.prodMk_nhds hb).prodMk_nhds hL)

private theorem physicalTime_zero (a b : ℝ) : physicalTime a b unitTimeZero = a := by
  simp [unitTimeZero]

private theorem physicalTime_one (a b : ℝ) : physicalTime a b unitTimeOne = b := by
  simp [unitTimeOne]

def arcticBlockBridgeLaw {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) (σ : Configuration (n + 1)) (u : ℝ) : ProbabilityMeasure (Block m) :=
  rescaledBridgeLaw P.weights 0 (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ))
    (arcticBlock_partition_pos B P.weights σ) (arcticBlockIntercept P n u B.firstRow)
    (stepMean P.weights u) (probeVerticalScale P n u)

theorem probabilityOn_configurationFiber_extractBlock_eq {n m d : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u) (hd : 0 < d)
    (F : Set (Block m)) (hF : MeasurableSet F) :
    (by
      classical
      exact Gibbs.probabilityOn (B.configurationFiberFinset σ) (Configuration.weight P.weights)
        (fun τ => extractBlock (arcticGridTime P n u B.firstRow) (arcticGridTime P n u B.endRow)
          B.firstRank m (arcticEnsemble P τ u) ∈ F)) =
      (arcticBlockBridgeLaw B P σ u : Measure (Block m)).real F := by
  classical
  let ψ := rescaledArray (m := m) (n := d) (B := n + 1) 0
    (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u) (probeVerticalScale P n u)
  let μ := RowBridge.probabilityMeasure P.weights 0 (B.data (Configuration.pathCoordinatesEquiv (n + 1) σ))
    (arcticBlock_partition_pos B P.weights σ)
  have hL (τ : Configuration (n + 1)) :
      (extractBlock (arcticGridTime P n u B.firstRow) (arcticGridTime P n u B.endRow)
        B.firstRank m (arcticEnsemble P τ u) ∈ F) ↔
          ψ (B.extract (Configuration.pathCoordinatesEquiv (n + 1) τ)) ∈ F := by
    rw [← arcticRescaledArray_eq_extractBlock B P τ hu hd]
  have hEq : (B.configurationFiberFinset σ).filter (fun τ =>
       extractBlock (arcticGridTime P n u B.firstRow) (arcticGridTime P n u B.endRow)
        B.firstRank m (arcticEnsemble P τ u) ∈ F) =
      (B.configurationFiberFinset σ).filter (fun τ => ψ (B.extract (Configuration.pathCoordinatesEquiv (n + 1) τ)) ∈ F) :=
    Finset.filter_congr fun τ _ => hL τ
  unfold Gibbs.probabilityOn
  rw [hEq]
  change Gibbs.probabilityOn _ _ (fun τ => ψ (B.extract (Configuration.pathCoordinatesEquiv (n + 1) τ)) ∈ F) =
    (μ.map ψ).real F
  rw [B.conditional_eq_rowBridge P.weights σ (fun x => ψ x ∈ F), Measure.real,
    Measure.map_apply (measurable_of_countable _) hF]
  exact (RowBridge.probabilityMeasure_real_apply _ _ _ _ (ψ ⁻¹' F)).symm

set_option maxHeartbeats 2400000 in
/-- Actual lattice blocks cut from convergent arctic configurations
converge to the diffusion-two Brownian Gibbs resampling kernel. -/
theorem tendsto_arcticBlockBridgeLaw (P : Parameters) {k m : ℕ}
    (N d : ℕ → ℕ) (hN : Tendsto N atTop atTop) (σ : ∀ i, Configuration (N i + 1))
    (B : ∀ i, Resampling.Block (N i + 1) m (d i)) (hK : ∀ i, (B i).firstRank = k)
    (hBot : ∀ i, (B i).lowerRank < (B i).firstRow) (hd : ∀ i, 0 < d i)
    (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) {v : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v))
    {L : Ensemble} (hL : StrictlyOrdered L)
    (hLs : Tendsto (fun i => arcticEnsemble P (σ i) (u i)) atTop (𝓝 L))
    {a b : ℝ} (hab : a < b)
    (ha : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).firstRow) atTop (𝓝 a))
    (hb : Tendsto (fun i => arcticGridTime P (N i) (u i) (B i).endRow) atTop (𝓝 b)) :
    Tendsto (fun i => arcticBlockBridgeLaw (B i) P (σ i) (u i)) atTop
      (𝓝 (avoidanceBlockLaw (by norm_num : (0 : ℝ) < 2) hab k m L hL)) := by
  let W := P.weights
  let Ls (i : ℕ) := arcticEnsemble P (σ i) (u i)
  let π (i : ℕ) := Configuration.pathCoordinatesEquiv (N i + 1) (σ i)
  let D (i : ℕ) := (B i).data (π i)
  let as (i : ℕ) := arcticGridTime P (N i) (u i) (B i).firstRow
  let bs (i : ℕ) := arcticGridTime P (N i) (u i) (B i).endRow
  let A (i : ℕ) := arcticBlockIntercept P (N i) (u i) (B i).firstRow
  let R (i : ℕ) := probeVerticalScale P (N i) (u i)
  let H (i : ℕ) := probeTimeScale P (N i) (u i)
  let S := Icc (v / 2) (2 * v)
  have hS : IsCompact S := isCompact_Icc
  have hSpos : S ⊆ Ioi 0 := fun _ hx => (half_pos hv).trans_le hx.1
  have huS : ∀ᶠ i in atTop, u i ∈ S := hU (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨hRtop, hHtop, _⟩ := tendsto_probe_scales P N hN u hv hU
  have hR (i : ℕ) : 0 < R i := probeVerticalScale_pos P (N i) (hu i)
  have hH (i : ℕ) : 0 < H i := probeTimeScale_pos P (N i) (hu i)
  have hDur : Tendsto (fun i => (d i : ℝ) / H i) atTop (𝓝 (b - a)) := by
    exact (hb.sub ha).congr (fun i => arcticBlockGridTime_duration P (B i) (u i))
  have hDtopR : Tendsto (fun i => (d i : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hHtop.const_mul_atTop (half_pos (sub_pos.mpr hab)))
    filter_upwards [hDur.eventually_const_lt (half_lt_self (sub_pos.mpr hab))] with i hi
    exact (le_div_iff₀ (hH i)).mp hi.le
  have hDtop : Tendsto d atTop atTop := tendsto_atTop.mpr fun M =>
    (hDtopR.eventually_ge_atTop (M : ℝ)).mono fun i hi => by exact_mod_cast hi
  have hScale := tendsto_probeBlockScale_div_probeVerticalScale P N d u u hu hu hv hU hU hDur
  have hMean := (hasDerivAt_stepMean W hv).continuousAt.tendsto.comp hU
  have hDrift : Tendsto (fun i => stepMean W (u i) / R i) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hMean.mul (tendsto_inv_atTop_zero.comp hRtop)
  have hRanks (j : ℕ) := tendsto_rank_at_interval hLs j ha hb
  have hBeg (j : Fin (m + 1)) : Tendsto
      (fun i => ((column 0 ((D i).start j) : ℝ) - A i) / R i) atTop (𝓝 (L (k + j) a)) := by
    have he := (continuous_eval_const (x := unitTimeZero)).continuousAt.tendsto.comp (hRanks (k + j.val))
    change Tendsto (fun i => Ls i (k + j) (physicalTime (as i) (bs i) unitTimeZero)) atTop
      (𝓝 (L (k + j) (physicalTime a b unitTimeZero))) at he
    simp only [physicalTime_zero] at he
    refine he.congr fun i => ?_
    have h := arcticBlock_extract_grid (B i) P (σ i) (hu i) j 0
    simp only [Resampling.Block.absRank, hK, Resampling.Block.absRow, Fin.val_zero, Nat.add_zero,
      rescaleColumn, Nat.cast_zero, mul_zero, sub_zero] at h
    exact h
  have hEnd (j : Fin (m + 1)) : Tendsto
      (fun i => ((column 0 ((D i).finish j) : ℝ) - A i -
        stepMean W (u i) * (d i : ℝ)) / R i) atTop (𝓝 (L (k + j) b)) := by
    have he := (continuous_eval_const (x := unitTimeOne)).continuousAt.tendsto.comp (hRanks (k + j.val))
    change Tendsto (fun i => Ls i (k + j) (physicalTime (as i) (bs i) unitTimeOne)) atTop
      (𝓝 (L (k + j) (physicalTime a b unitTimeOne))) at he
    simp only [physicalTime_one] at he
    refine he.congr fun i => ?_
    have h := arcticBlock_extract_grid (B i) P (σ i) (hu i) j (Fin.last (d i))
    simpa only [Resampling.Block.absRank, hK, Resampling.Block.absRow, Fin.val_last, rescaleColumn] using h
  have hLower : ∀ ε > 0, ∀ᶠ i in atTop, ∀ t : Fin (d i + 1),
      |rescaleColumn (A i) (stepMean W (u i)) (R i) t ((D i).lower.height t) -
        lowerWallPath a b k m L (bridgeGrid (d i) t)| ≤ ε := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hRanks (k + m + 1)) ε hε] with i hi t
    have hRank : (B i).lowerRank = k + m + 1 := by
      simp [Resampling.Block.lowerRank, Resampling.Block.lastRank, hK]
    have hPres : (B i).lowerRank < (B i).absRow t := (hBot i).trans_le (Nat.le_add_right _ _)
    have he := arcticBlock_lower_grid (B i) P (σ i) (hu i) t hPres
    rw [hRank, arcticBlockGridTime_linear P (B i) (hu i) (hd i)] at he
    rw [← he, ← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans hi.le
  have hUpper : ∀ ε > 0, ∀ᶠ i in atTop, 0 < k → ∀ t : Fin (d i + 1),
      |rescaleColumn (A i) (stepMean W (u i)) (R i) t ((D i).upper.height t) -
        upperWallPath a b k L (bridgeGrid (d i) t)| ≤ ε := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hRanks (k - 1)) ε hε] with i hi hk t
    have hPres : 0 < (B i).firstRank := hK i ▸ hk
    have he := arcticBlock_upper_grid (B i) P (σ i) (hu i) t hPres
    rw [hK i, arcticBlockGridTime_linear P (B i) (hu i) (hd i)] at he
    rw [← he, ← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans hi.le
  have hNone (h0 : k = 0) (i : ℕ) : (D i).upper = Wall.absent (d i) := by
    simp [D, Resampling.Block.data, hK, h0, Wall.absent]
  have hLowerActive (i : ℕ) (t : Fin (d i + 1)) : (D i).lower.orderActive t = true := by
    have hp : (B i).lowerRank < (B i).absRow t := (hBot i).trans_le (Nat.le_add_right _ _)
    simp [D, Resampling.Block.data, hp]
  have hUpperActive (hk : 0 < k) (i : ℕ) (t : Fin (d i + 1)) :
      (D i).upper.orderActive t = true := by
    simp [D, Resampling.Block.data, hK, hk]
  exact tendsto_rescaledBridgeLaw W P.weights_admissible hS hSpos d (fun i => N i + 1) D
    (fun _ => 0) A u R hd hDtop (fun i => arcticBlock_start_le_finish (B i) (σ i))
    (fun i => arcticBlock_partition_pos (B i) W (σ i)) hu huS hR
    (by norm_num) hab k L hL hBeg hEnd hScale hDrift hNone hLowerActive hUpperActive hLower hUpper

end

end SixVertexJams.WindowLowerTail
