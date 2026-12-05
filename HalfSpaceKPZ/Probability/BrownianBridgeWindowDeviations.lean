module

public import HalfSpaceKPZ.Probability.BrownianBridgeShrinkingProbe

/-! # Free bridge excursions on short windows -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- A bridge rises strictly above the threshold at some time in the window. -/
@[expose] def brownianBridgeRise (σ : ℝ) (T : ℝ≥0) (x y r : ℝ) : Set C(ℝ≥0,ℝ) :=
  {p | ∃ u ≤ T, r < scaledBrownianBridgePath σ T x y p u}

theorem scaledBrownianBridgePath_neg_apply (σ : ℝ) (T : ℝ≥0) (x y : ℝ)
    (p : C(ℝ≥0,ℝ)) (u : ℝ≥0) :
    scaledBrownianBridgePath σ T (-x) (-y) (-p) u = -scaledBrownianBridgePath σ T x y p u := by
  simp only [scaledBrownianBridgePath, smul_apply, smul_eq_mul, brownianBridgePath,
    ContinuousMap.coe_mk, bridge, centeredBridge, neg_apply, neg_div]
  ring

theorem brownianBridgeRise_eq_preimage_neg (σ : ℝ) (T : ℝ≥0) (x y r : ℝ) :
    brownianBridgeRise σ T x y r =
      (fun p : C(ℝ≥0,ℝ) ↦ -p) ⁻¹' brownianBridgeDip σ T (-x) (-y) (-r) := by
  ext p
  simp only [brownianBridgeRise, brownianBridgeDip, brownianBridgeCrossesLower,
    mem_ofPred_eq, mem_preimage, ContinuousMap.const_apply, scaledBrownianBridgePath_neg_apply, neg_lt_neg_iff]

theorem measurableSet_brownianBridgeRise (σ : ℝ) (T : ℝ≥0) (x y r : ℝ) :
    MeasurableSet (brownianBridgeRise σ T x y r) := by
  rw [brownianBridgeRise_eq_preimage_neg]
  exact (measurableSet_brownianBridgeDip ..).preimage measurePreserving_neg_brownianPath.measurable

/-- The mass of an upward excursion is the reflection formula for a dip at the negated data. -/
theorem measure_brownianBridgeRise {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    {x y r : ℝ} (hx : x < r) (hy : y < r) :
    brownianPathLaw (brownianBridgeRise σ T x y r) =
      ENNReal.ofReal (exp (-2*(r-x)*(r-y)/(σ^2*(T:ℝ)))) := by
  rw [brownianBridgeRise_eq_preimage_neg,
    ← Measure.map_apply measurePreserving_neg_brownianPath.measurable (measurableSet_brownianBridgeDip ..),
    measurePreserving_neg_brownianPath.map_eq,
    measure_brownianBridgeDip hσ hT (neg_lt_neg hx) (neg_lt_neg hy)]
  simp only [neg_sub_neg]

/-- The free bridge has vanishing lower-tail excursion mass on short windows
whose endpoints approach a common height above the threshold. -/
theorem tendsto_measure_brownianBridgeDip_zero {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n)
    (hSmall : Tendsto T atTop (𝓝 0)) {σ : ℝ} (hσ : 0 < σ)
    {x y : ℕ → ℝ} {m r : ℝ} (hx : Tendsto x atTop (𝓝 m)) (hy : Tendsto y atTop (𝓝 m))
    (hr : r < m) :
    Tendsto (fun n ↦ brownianPathLaw (brownianBridgeDip σ (T n) (x n) (y n) r)) atTop (𝓝 0) := by
  obtain ⟨z,hzr,hzm⟩ := exists_between hr
  have hExp := tendsto_bridgeProbe_exp hT hSmall hσ (c := 2*(z-r)^2) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
    (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [hx.eventually_const_lt hzm,hy.eventually_const_lt hzm] with n hxn hyn
  rw [measure_brownianBridgeDip hσ (hT n) (hzr.trans hxn) (hzr.trans hyn)]
  apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr _)
  have hp : (z-r)^2 ≤ (x n-r)*(y n-r) := by
    rw [pow_two]
    exact mul_le_mul (sub_le_sub_right hxn.le r) (sub_le_sub_right hyn.le r)
      (sub_nonneg.mpr hzr.le) (sub_nonneg.mpr (hzr.trans hxn).le)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The free bridge has vanishing upper-tail excursion mass on short windows
whose endpoints approach a common height below the threshold. -/
theorem tendsto_measure_brownianBridgeRise_zero {T : ℕ → ℝ≥0} (hT : ∀ n, 0 < T n)
    (hSmall : Tendsto T atTop (𝓝 0)) {σ : ℝ} (hσ : 0 < σ)
    {x y : ℕ → ℝ} {m r : ℝ} (hx : Tendsto x atTop (𝓝 m)) (hy : Tendsto y atTop (𝓝 m))
    (hr : m < r) :
    Tendsto (fun n ↦ brownianPathLaw (brownianBridgeRise σ (T n) (x n) (y n) r)) atTop (𝓝 0) := by
  have h := tendsto_measure_brownianBridgeDip_zero hT hSmall hσ hx.neg hy.neg (neg_lt_neg hr)
  refine h.congr fun n ↦ ?_
  rw [brownianBridgeRise_eq_preimage_neg,
    ← Measure.map_apply measurePreserving_neg_brownianPath.measurable (measurableSet_brownianBridgeDip ..),
    measurePreserving_neg_brownianPath.map_eq]

end HalfSpaceKPZ
