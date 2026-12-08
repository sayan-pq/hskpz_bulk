import SixVertexJams.BrownianBridge
import SixVertexJams.BrownianTubeGeometry
import SixVertexJams.BrownianTubeNoise
import Mathlib.Tactic.Abel
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Positive Brownian path tubes

Finite midpoint coordinates approximate a specified continuous target.
A positive Gaussian cylinder restricts those coordinates, and the
remaining levels stay uniformly small on a positive-mass subset.
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

noncomputable section

private def approximationRemainingError (N : ℕ) : ℝ :=
  ∑' k : ℕ, splitAmplitude (N + k) / 2 * levelNoiseBound (N + k)

private theorem tendsto_approximationRemainingError :
    Tendsto approximationRemainingError atTop (𝓝 0) := by
  let r := Real.sqrt (1 / 2 : ℝ) * (4 / 3)
  have hq : Real.sqrt (1 / 2 : ℝ) < 3 / 4 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have he (n : ℕ) : splitAmplitude n / 2 * levelNoiseBound n = r ^ n / 2 := by
    simp only [splitAmplitude_pow, levelNoiseBound, r, mul_pow]
    ring
  have hTail (N : ℕ) : approximationRemainingError N = r ^ N * ((1 - r)⁻¹ / 2) := by
    unfold approximationRemainingError
    simp_rw [he, pow_add, div_eq_mul_inv, mul_assoc, tsum_mul_left,
      tsum_mul_right, tsum_geometric_of_lt_one hr₀ hr₁]
  rw [show approximationRemainingError = fun N => r ^ N * ((1 - r)⁻¹ / 2) from funext hTail]
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const ((1 - r)⁻¹ / 2)

private theorem norm_limit_sub_approx_le (N : ℕ) (ω : NoiseSpace)
    (hω : ∀ n ≥ N, ∀ j : Fin (2 ^ n), |ω (freshIndex n j)| ≤ levelNoiseBound n) :
    ‖brownianUnitSample ω - brownianApprox N ω‖ ≤ approximationRemainingError N := by
  have hC := cauchySeq_brownianApprox_of_eventually (eventually_atTop.2 ⟨N, hω⟩)
  have hLim : Tendsto (fun n => brownianApprox n ω) atTop (𝓝 (brownianUnitSample ω)) := by
    rw [brownianUnitSample, dif_pos hC]
    exact (cauchySeq_tendsto_of_complete hC).choose_spec
  have hLim' : Tendsto (fun k => brownianApprox (N + k) ω) atTop (𝓝 (brownianUnitSample ω)) := by
    simpa only [Function.comp_def, Nat.add_comm N] using hLim.comp (tendsto_add_atTop_nat N)
  have hsum : Summable (fun k => splitAmplitude (N + k) / 2 * levelNoiseBound (N + k)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).2 summable_level_increments
  have hd (k : ℕ) : dist (brownianApprox (N + k) ω) (brownianApprox (N + k.succ) ω) ≤
      splitAmplitude (N + k) / 2 * levelNoiseBound (N + k) := by
    rw [dist_comm, dist_eq_norm, Nat.add_succ]
    exact norm_brownianApprox_succ_sub_le _ _ (by unfold levelNoiseBound; positivity)
      (hω _ (Nat.le_add_right _ _))
  have h := dist_le_tsum_of_dist_le_of_tendsto _ hd hsum hLim' 0
  rw [Nat.add_zero, dist_comm, dist_eq_norm] at h
  simpa only [Nat.zero_add, approximationRemainingError] using h

private theorem tendsto_lipschitz_mesh (L : ℝ) :
    Tendsto (fun n : ℕ => L / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)).const_mul L
  simpa only [mul_zero, one_div, inv_pow, ← div_eq_mul_inv] using h

/-- Any continuous path starting at zero has positive Brownian tube mass. -/
theorem brownianUnitMeasure_tube_pos (f : UnitPath)
    (h0 : f unitTimeZero = 0) {ε : ℝ} (hε : 0 < ε) :
    0 < brownianUnitMeasure (Metric.ball f ε) := by
  have hε₄ : 0 < ε / 4 := by positivity
  obtain ⟨δ₀, hδ₀, hClose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 4) hε₄
  have hMesh := (tendsto_lipschitz_mesh 1).eventually_lt_const hδ₀
  have hErr := tendsto_approximationRemainingError.eventually_lt_const (show 0 < ε / 4 by positivity)
  have hMass := tendsto_normalNoiseTailMass.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by norm_num)
  obtain ⟨N, hNmesh, hNerror, hNmass⟩ := (hMesh.and (hErr.and hMass)).exists
  obtain ⟨ω₀, h0near⟩ := exists_brownianApprox_near_of_modulus N f hε₄.le
    (fun _ _ h => (hClose (h.trans_lt hNmesh)).le) h0
  let δ := ε / (4 * (2 : ℝ) ^ N)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : (2 : ℝ) ^ N * δ = ε / 4 := by
    dsimp [δ]
    field_simp
  have hpos := normalProduct_initialCylinder_diff_badFuture_pos N ω₀ hδ hNmass
  change 0 < (normalProduct.map brownianUnitSample) (Metric.ball f ε)
  rw [Measure.map_apply_of_aemeasurable aemeasurable_brownianUnitSample Metric.isOpen_ball.measurableSet]
  apply hpos.trans_le
  apply measure_mono
  intro ω hω
  have hlow (i : NoiseIndex) (hi : i ∈ noiseHistory N) : |ω i - ω₀ i| ≤ δ := by
    have hx : ω i ∈ Ioo (ω₀ i - δ) (ω₀ i + δ) := hω.1 i hi
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hnear := norm_brownianApprox_sub_le_of_history N ω ω₀ hδ.le hlow
  rw [hδeq] at hnear
  have hlate (n : ℕ) (hn : N ≤ n) (j : Fin (2 ^ n)) :
      |ω (freshIndex n j)| ≤ levelNoiseBound n := by
    by_contra! hj
    have hc : ω ∈ normalLevelFailure n := mem_iUnion.mpr ⟨j, hj⟩
    have he : n = N + (n - N) := (Nat.add_sub_of_le hn).symm
    exact hω.2 (mem_iUnion.mpr ⟨n - N, he ▸ hc⟩)
  have hTail := norm_limit_sub_approx_le N ω hlate
  change dist (brownianUnitSample ω) f < ε
  rw [dist_eq_norm]
  have hsum : ‖brownianUnitSample ω - f‖ ≤ approximationRemainingError N + ε / 4 + ε / 4 := by
    have hEq : brownianUnitSample ω - f =
        (brownianUnitSample ω - brownianApprox N ω) +
          (brownianApprox N ω - brownianApprox N ω₀) + (brownianApprox N ω₀ - f) := by
      abel
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hTail hnear)) h0near)
  exact hsum.trans_lt (by linarith only [hNerror, hε])

theorem brownianUnitMeasure_lipschitz_tube_pos (f : UnitPath) {L : ℝ≥0}
    (_hf : LipschitzWith L f) (h0 : f unitTimeZero = 0) {ε : ℝ} (hε : 0 < ε) :
    0 < brownianUnitMeasure (Metric.ball f ε) := brownianUnitMeasure_tube_pos f h0 hε

private theorem norm_bridgeFromBrownian_sub_le (f g : UnitPath)
    (h1 : f unitTimeOne = 0) :
    ‖bridgeFromBrownian g - f‖ ≤ 2 * ‖g - f‖ := by
  have hTime : ‖unitTimePath‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).2
    intro t
    change ‖(t : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact t.property.2
  have hEval := ContinuousMap.norm_coe_le_norm (g - f) unitTimeOne
  rw [ContinuousMap.sub_apply, h1, sub_zero] at hEval
  change ‖g - g unitTimeOne • unitTimePath - f‖ ≤ _
  rw [show g - g unitTimeOne • unitTimePath - f =
    (g - f) - g unitTimeOne • unitTimePath by abel]
  calc
    _ ≤ ‖g - f‖ + ‖g unitTimeOne • unitTimePath‖ := norm_sub_le _ _
    _ = ‖g - f‖ + ‖g unitTimeOne‖ * ‖unitTimePath‖ := by rw [norm_smul]
    _ ≤ ‖g - f‖ + ‖g - f‖ * 1 := add_le_add_right (mul_le_mul hEval hTime
      (norm_nonneg _) (norm_nonneg _)) _
    _ = _ := by ring

/-- A continuous target with zero endpoints has positive tube mass for the
standard Brownian bridge. -/
theorem brownianUnitBridgeMeasure_tube_pos (f : UnitPath)
    (h0 : f unitTimeZero = 0) (h1 : f unitTimeOne = 0)
    {ε : ℝ} (hε : 0 < ε) : 0 < brownianUnitBridgeMeasure (Metric.ball f ε) := by
  unfold brownianUnitBridgeMeasure
  rw [Measure.map_apply continuous_bridgeFromBrownian.measurable Metric.isOpen_ball.measurableSet]
  apply (brownianUnitMeasure_tube_pos f h0 (show 0 < ε / 2 by positivity)).trans_le
  apply measure_mono
  intro g hg
  change dist (bridgeFromBrownian g) f < ε
  rw [dist_eq_norm]
  have hg' : ‖g - f‖ < ε / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hg
  exact (norm_bridgeFromBrownian_sub_le f g h1).trans_lt (by linarith)

theorem brownianUnitBridgeMeasure_lipschitz_tube_pos (f : UnitPath) {L : ℝ≥0}
    (_hf : LipschitzWith L f) (h0 : f unitTimeZero = 0) (h1 : f unitTimeOne = 0)
    {ε : ℝ} (hε : 0 < ε) : 0 < brownianUnitBridgeMeasure (Metric.ball f ε) :=
  brownianUnitBridgeMeasure_tube_pos f h0 h1 hε

end

end SixVertexJams.Brownian
