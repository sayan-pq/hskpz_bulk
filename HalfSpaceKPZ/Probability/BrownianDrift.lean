module

public import HalfSpaceKPZ.Probability.BridgeBarrier
public import HalfSpaceKPZ.Probability.BrownianGrowth
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Barrier crossings for Brownian motion with a linear drift -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- The event of a crossing by the Brownian path after subtracting drift `b`. -/
@[expose] def brownianDriftCrossingBefore (a b : ℝ) (T : ℝ≥0) : Set C(ℝ≥0, ℝ) :=
  {p | ∃ t < T, a < p t - b * (t : ℝ)}

private noncomputable def driftPath (b : ℝ) (p : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) where
  toFun t := p t - b * (t : ℝ)
  continuous_toFun := p.continuous.sub (continuous_const.mul NNReal.continuous_coe)

private theorem map_driftEndpoint_centeredBridge (b : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ (p T - b * (T : ℝ), brownianCenteredBridge T p)) =
      (gaussianReal (-b * (T : ℝ)) T).prod (brownianCenteredBridgeLaw T) := by
  let F (p : C(ℝ≥0, ℝ)) := (p T, brownianCenteredBridge T p)
  let U (z : ℝ × (Iic T → ℝ)) := (z.1 - b * (T : ℝ), z.2)
  have hF : Measurable F := (ContinuousMap.measurable_eval T).prodMk (measurable_brownianCenteredBridge T)
  have hU : Measurable U := (measurable_fst.sub_const _).prodMk measurable_snd
  change brownianPathLaw.map (U ∘ F) = _
  rw [← Measure.map_map hU hF, map_brownianEndpoint_centeredBridge hT]
  change ((gaussianReal 0 T).prod (brownianCenteredBridgeLaw T)).map
      (Prod.map (fun y : ℝ ↦ y - b * (T : ℝ)) id) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, gaussianReal_map_sub_const,
    Measure.map_id, zero_sub, neg_mul]

private theorem driftPath_mem_crossing_iff (a b : ℝ) {T : ℝ≥0} (hT : 0 < T) (p : C(ℝ≥0, ℝ)) :
    (p T - b * (T : ℝ), brownianCenteredBridge T p) ∈ bridgeCrossingSet a hT ↔
      p ∈ brownianDriftCrossingBefore a b T := by
  have h := mem_brownianBridgePath_crossing_iff (a := a) (y := p T - b * (T : ℝ)) hT p
  rw [← h]
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have heq : brownianBridgePath T 0 (p T - b * (T : ℝ)) p = driftPath b p := by
    ext t
    change p t - (t : ℝ) / (T : ℝ) * p T + (0 + (t : ℝ) / (T : ℝ) * (p T - b * (T : ℝ) - 0)) = _
    change _ = p t - b * (t : ℝ)
    field_simp
    ring
  rw [heq]
  rfl

theorem measurableSet_brownianDriftCrossingBefore (a b : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    MeasurableSet (brownianDriftCrossingBefore a b T) := by
  have hEq : brownianDriftCrossingBefore a b T =
      (fun p : C(ℝ≥0, ℝ) ↦ (p T - b * (T : ℝ), brownianCenteredBridge T p)) ⁻¹'
        bridgeCrossingSet a hT := by
    ext p
    exact (driftPath_mem_crossing_iff a b hT p).symm
  rw [hEq]
  exact ((ContinuousMap.measurable_eval T).sub_const _ |>.prodMk (measurable_brownianCenteredBridge T))
    (measurableSet_bridgeCrossingSet a hT)

/-- Conditional on the drifted endpoint, the bridge law has the same centered part. -/
theorem measure_brownianDriftCrossingBefore_eq_lintegral (a b : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw (brownianDriftCrossingBefore a b T) =
      ∫⁻ y, bridgeCrossingChance a hT y ∂gaussianReal (-b * (T : ℝ)) T := by
  let F (p : C(ℝ≥0, ℝ)) := (p T - b * (T : ℝ), brownianCenteredBridge T p)
  have hF : Measurable F := ((ContinuousMap.measurable_eval T).sub_const _).prodMk
    (measurable_brownianCenteredBridge T)
  have hA := measurableSet_bridgeCrossingSet a hT
  have hEq : brownianDriftCrossingBefore a b T = F ⁻¹' bridgeCrossingSet a hT := by
    ext p
    exact (driftPath_mem_crossing_iff a b hT p).symm
  rw [hEq, ← Measure.map_apply hF hA, map_driftEndpoint_centeredBridge b hT, Measure.prod_apply hA]
  rfl

private theorem setLIntegral_gaussian_bridge_tilt (a b : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    (∫⁻ y in Iio a, ENNReal.ofReal (Real.exp (2 * a * (y - a) / (T : ℝ)))
        ∂gaussianReal (-b * (T : ℝ)) T) =
      ENNReal.ofReal (Real.exp (-2 * a * b)) * gaussianReal (2 * a - b * (T : ℝ)) T (Iio a) := by
  let c : ℝ := -b * (T : ℝ)
  let E (m y : ℝ) := ENNReal.ofReal (Real.exp ((m * y - m ^ 2 / 2) / (T : ℝ)))
  let F (y : ℝ) := ENNReal.ofReal (Real.exp (2 * a * (y - a) / (T : ℝ)))
  have hE (m : ℝ) : Measurable (E m) := by dsimp [E]; fun_prop
  have hF : Measurable F := by dsimp [F]; fun_prop
  have heq : 2 * a - b * (T : ℝ) = 2 * a + c := by dsimp [c]; ring
  change (∫⁻ y in Iio a, F y ∂gaussianReal c T) = _
  rw [heq, gaussianReal_mean_eq_withDensity c hT.ne', gaussianReal_mean_eq_withDensity (2 * a + c) hT.ne']
  change (∫⁻ y in Iio a, F y ∂(gaussianReal 0 T).withDensity (E c)) =
    ENNReal.ofReal (Real.exp (-2 * a * b)) * ((gaussianReal 0 T).withDensity (E (2 * a + c))) (Iio a)
  rw [restrict_withDensity measurableSet_Iio, lintegral_withDensity_eq_lintegral_mul _ (hE c) hF,
    withDensity_apply _ measurableSet_Iio, ← lintegral_const_mul _ (hE (2 * a + c))]
  apply lintegral_congr
  intro y
  simp only [E, F, c, Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  ring

/-- Finite-horizon upper crossing law with drift, expressed by the two Gaussian tails. -/
theorem measure_brownianDriftCrossingBefore (a b : ℝ) (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw (brownianDriftCrossingBefore a b T) =
      gaussianReal (-b * (T : ℝ)) T (Ici a) +
        ENNReal.ofReal (Real.exp (-2 * a * b)) * gaussianReal (b * (T : ℝ)) T (Ioi a) := by
  rw [measure_brownianDriftCrossingBefore_eq_lintegral a b hT]
  let μ := gaussianReal (-b * (T : ℝ)) T
  have hm : Measurable (bridgeCrossingChance a hT) := measurable_bridgeCrossingChance a hT
  change (∫⁻ y, bridgeCrossingChance a hT y ∂μ) = _
  rw [← lintegral_add_compl _ measurableSet_Iio, compl_Iio]
  have hU : (∫⁻ y in Ici a, bridgeCrossingChance a hT y ∂μ) = μ (Ici a) := by
    have : NullSingletonClass μ := nullSingletonClass_gaussianReal hT.ne'
    have hne : ∀ᵐ y ∂μ, y ≠ a := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := μ) a
    have hA : ∀ᵐ y ∂μ.restrict (Ici a), bridgeCrossingChance a hT y = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hne] with y hy hne'
      exact bridgeCrossingChance_eq_one_of_lt hT (lt_of_le_of_ne hy hne'.symm)
    rw [lintegral_congr_ae hA, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hL : (∫⁻ y in Iio a, bridgeCrossingChance a hT y ∂μ) =
      ENNReal.ofReal (Real.exp (-2 * a * b)) * gaussianReal (2 * a - b * (T : ℝ)) T (Iio a) := by
    rw [← setLIntegral_gaussian_bridge_tilt a b hT]
    exact setLIntegral_congr_fun measurableSet_Iio fun y hy ↦ bridgeCrossingChance_eq ha hT hy
  have hTail : gaussianReal (2 * a - b * (T : ℝ)) T (Iio a) =
      gaussianReal (b * (T : ℝ)) T (Ioi a) := by
    have h := gaussianReal_map_const_sub (v := T) (μ := 2 * a - b * (T : ℝ)) (2 * a)
    rw [show 2 * a - (2 * a - b * (T : ℝ)) = b * (T : ℝ) by ring] at h
    rw [← h, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext y
    change y < a ↔ a < 2 * a - y
    constructor <;> intro hy <;> linarith
  rw [hL, hU, hTail, add_comm]

private theorem tendsto_gaussianReal_neg_drift_Ici (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun T : ℝ≥0 ↦ gaussianReal (-b * (T : ℝ)) T (Ici a)) atTop (𝓝 0) := by
  let C := gaussianFourthMoment / (b / 2) ^ (4 : ℕ)
  have hco : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hsmall : Tendsto (fun T : ℝ≥0 ↦ ENNReal.ofReal (C * ((T : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hco)).const_mul C
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hh : 0 < b / 2 := by positivity
  filter_upwards [hco.eventually_ge_atTop (-a / (b / 2)), eventually_gt_atTop (0 : ℝ≥0),
    ENNReal.tendsto_nhds_zero.mp hsmall ε hε] with T hlarge hT hsmallT
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hbound : b * (T : ℝ) / 2 ≤ a + b * (T : ℝ) := by
    have h := (div_le_iff₀ hh).mp hlarge
    linarith only [h]
  let μ := gaussianReal 0 T
  have hId : HasLaw (id : ℝ → ℝ) (gaussianReal 0 T) μ := ⟨aemeasurable_id, Measure.map_id⟩
  have hTranslate := gaussianReal_add_const hId (-b * (T : ℝ))
  rw [zero_add] at hTranslate
  change gaussianReal (-b * (T : ℝ)) T {x | a ≤ x} ≤ _
  rw [← hTranslate.measure_eq measurableSet_Ici]
  refine ((measure_mono (fun y hy ↦ ?_)).trans
    ((measure_abs_ge_of_hasLaw_gaussianReal hId (show 0 < b * (T : ℝ) / 2 by positivity)).trans_eq ?_)).trans hsmallT
  · change b * (T : ℝ) / 2 ≤ |y|
    change a ≤ y + -b * (T : ℝ) at hy
    exact (hbound.trans (by linarith only [hy])).trans (le_abs_self y)
  · congr 1
    dsimp [C]
    field_simp [hb.ne', hT'.ne']

private theorem tendsto_gaussianReal_pos_drift_Ioi (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun T : ℝ≥0 ↦ gaussianReal (b * (T : ℝ)) T (Ioi a)) atTop (𝓝 1) := by
  have hEq (T : ℝ≥0) : gaussianReal (b * (T : ℝ)) T (Ioi a) =
      1 - gaussianReal (-b * (T : ℝ)) T (Ici (-a)) := by
    have h := gaussianReal_map_neg (μ := b * (T : ℝ)) (v := T)
    rw [← neg_mul] at h
    rw [← h, Measure.map_apply (by fun_prop) measurableSet_Ici,
      show (fun y : ℝ ↦ -y) ⁻¹' Ici (-a) = Iic a by ext y; simp only [mem_preimage, mem_Ici, mem_Iic, neg_le_neg_iff],
      ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
  simp_rw [hEq]
  simpa only [Function.comp_def, tsub_zero] using (ENNReal.continuous_sub_left (a := 1) ENNReal.one_ne_top).continuousAt.tendsto.comp
    (tendsto_gaussianReal_neg_drift_Ici (-a) hb)

/-- All-time upper crossing probability for Brownian motion with positive
negative-drift rate `b`. -/
theorem measure_brownianDrift_crossing (a : ℝ) (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    brownianPathLaw {p | ∃ t : ℝ≥0, a < p t - b * (t : ℝ)} =
      ENNReal.ofReal (Real.exp (-2 * a * b)) := by
  let T (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
  have hT (n : ℕ) : 0 < T n := by dsimp [T]; positivity
  let A (n : ℕ) := brownianDriftCrossingBefore a b (T n)
  have hmono : Monotone A := by
    intro n m hnm p hp
    obtain ⟨t, ht, hval⟩ := hp
    exact ⟨t, ht.trans_le (add_le_add (by exact_mod_cast hnm) le_rfl), hval⟩
  have hUnion : ⋃ n, A n = {p | ∃ t : ℝ≥0, a < p t - b * (t : ℝ)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      obtain ⟨t, _, ht⟩ := hn
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact mem_iUnion.mpr ⟨n, ⟨t, hn.trans_le (le_add_of_nonneg_right zero_le), ht⟩⟩
  have hlim : Tendsto (fun n ↦ brownianPathLaw (A n)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-2 * a * b)))) := by
    have hTlim : Tendsto T atTop atTop := by
      apply NNReal.tendsto_coe_atTop.mp
      simpa only [T, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
        (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
    simp_rw [A, measure_brownianDriftCrossingBefore a b ha (hT _)]
    have h₁ := (tendsto_gaussianReal_neg_drift_Ici a hb).comp hTlim
    have h₂ := (tendsto_gaussianReal_pos_drift_Ioi a hb).comp hTlim
    have h₂' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (-2 * a * b))) h₂
      (Or.inl one_ne_zero)
    simpa only [Function.comp_apply, mul_one, zero_add] using h₁.add h₂'
  rw [← hUnion]
  exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop hmono) hlim

private noncomputable def brownianSupGrid : Set ℝ≥0 :=
  Classical.choose (TopologicalSpace.exists_countable_dense ℝ≥0)

private theorem brownianSupGrid_countable : brownianSupGrid.Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense ℝ≥0)).1

private theorem brownianSupGrid_dense : Dense brownianSupGrid :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense ℝ≥0)).2

/-- A measurable version of the supremum of a Brownian path with linear drift. -/
noncomputable def brownianDriftSup (b : ℝ) (p : C(ℝ≥0, ℝ)) : ℝ :=
  ⨆ t : brownianSupGrid, p t - b * ((t : ℝ≥0) : ℝ)

theorem measurable_brownianDriftSup (b : ℝ) : Measurable (brownianDriftSup b) := by
  have := brownianSupGrid_countable.to_subtype
  apply Measurable.iSup
  exact fun t ↦ (ContinuousMap.measurable_eval (Y := ℝ) (t : ℝ≥0)).sub_const _

private theorem ae_bddAbove_driftPath {b : ℝ} (hb : 0 < b) :
    ∀ᵐ p : C(ℝ≥0, ℝ) ∂brownianPathLaw, BddAbove (range (⇑(driftPath b p))) := by
  filter_upwards [ae_tendsto_brownian_sub_drift isBrownianReal_eval_brownianPathLaw hb] with p hp
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hp.eventually_le_atBot (0 : ℝ))
  have hc : IsCompact (Icc (0 : ℝ≥0) T) := isCompact_Icc
  have hcap := (hc.image (driftPath b p).continuous).bddAbove
  obtain ⟨M, hM⟩ := hcap
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t ≤ T
  · exact (hM (mem_image_of_mem _ ⟨zero_le, ht⟩)).trans (le_max_left _ _)
  · exact (hT t (le_of_not_ge ht)).trans (le_max_right _ _)

/-- The measurable version agrees almost surely with the supremum over all real times. -/
theorem ae_brownianDriftSup_eq_sSup {b : ℝ} (hb : 0 < b) :
    ∀ᵐ p : C(ℝ≥0, ℝ) ∂brownianPathLaw,
      brownianDriftSup b p = sSup (range (fun t : ℝ≥0 ↦ p t - b * (t : ℝ))) := by
  filter_upwards [ae_bddAbove_driftPath hb] with p hbd
  let f := driftPath b p
  let g (t : brownianSupGrid) := f t
  have hsub : range g ⊆ range (⇑f) := by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩
  have hne : (range g).Nonempty := by
    obtain ⟨t, ht⟩ := brownianSupGrid_dense.nonempty
    exact ⟨g ⟨t, ht⟩, mem_range_self _⟩
  change sSup (range g) = sSup (range (⇑f))
  apply le_antisymm
  · exact csSup_le hne fun z hz ↦ le_csSup hbd (hsub hz)
  · apply csSup_le (range_nonempty _)
    let S := {t : ℝ≥0 | f t ≤ sSup (range g)}
    have hclosed : IsClosed S := isClosed_le f.continuous continuous_const
    have hQS : brownianSupGrid ⊆ S := fun t ht ↦ le_csSup (hbd.mono hsub) (mem_range_self (⟨t, ht⟩ : brownianSupGrid))
    rintro _ ⟨t, rfl⟩
    exact closure_minimal hQS hclosed (brownianSupGrid_dense t)

theorem measure_brownianDriftSup_gt {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    brownianPathLaw {p | a < brownianDriftSup b p} = ENNReal.ofReal (Real.exp (-2 * a * b)) := by
  rw [← measure_brownianDrift_crossing a ha hb]
  apply measure_congr
  filter_upwards [ae_brownianDriftSup_eq_sSup hb, ae_bddAbove_driftPath hb] with p hp hbd
  change BddAbove (range (fun t : ℝ≥0 ↦ p t - b * (t : ℝ))) at hbd
  rw [hp, lt_csSup_iff hbd (range_nonempty _)]
  simp only [mem_range, exists_exists_eq_and]

/-- The measurable drifted supremum bounds the Brownian path at every time
on a single event. -/
theorem ae_brownianDriftPath_le_sup {b : ℝ} (hb : 0 < b) :
    ∀ᵐ p : C(ℝ≥0,ℝ) ∂brownianPathLaw, ∀ t : ℝ≥0,
      p t - b * (t : ℝ) ≤ brownianDriftSup b p := by
  filter_upwards [ae_brownianDriftSup_eq_sSup hb,ae_bddAbove_driftPath hb] with p he hbdd t
  rw [he]
  exact le_csSup hbdd (mem_range_self t)

private theorem ae_nonneg_brownianDriftSup {b : ℝ} (hb : 0 < b) :
    ∀ᵐ p ∂brownianPathLaw, 0 ≤ brownianDriftSup b p := by
  filter_upwards [ae_brownianDriftSup_eq_sSup hb, ae_bddAbove_driftPath hb,
    isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp hbd h₀
  rw [hp]
  have hzero : p 0 - b * ((0 : ℝ≥0) : ℝ) = 0 := by simp [h₀]
  exact hzero ▸ le_csSup hbd (mem_range_self (0 : ℝ≥0))

/-- The Brownian supremum with drift `-b` has exponential law of rate `2*b`.
In particular drift `-b/2` gives rate `b`. -/
theorem hasLaw_brownianDriftSup_expMeasure {b : ℝ} (hb : 0 < b) :
    HasLaw (brownianDriftSup b) (expMeasure (2 * b)) brownianPathLaw := by
  let μ := brownianPathLaw.map (brownianDriftSup b)
  have : IsProbabilityMeasure μ := by
    constructor
    change (brownianPathLaw.map (brownianDriftSup b)) univ = 1
    rw [Measure.map_apply (measurable_brownianDriftSup b) MeasurableSet.univ, preimage_univ, measure_univ]
  have hrate : 0 < 2 * b := by positivity
  have := isProbabilityMeasure_expMeasure hrate
  refine ⟨(measurable_brownianDriftSup b).aemeasurable, ?_⟩
  change μ = expMeasure (2 * b)
  apply Measure.eq_of_cdf
  ext x
  have hpos (y : ℝ) (hy : 0 < y) : cdf μ y = cdf (expMeasure (2 * b)) y := by
    have hL : μ (Iic y) = 1 - ENNReal.ofReal (Real.exp (-2 * y * b)) := by
      have hT : μ (Ioi y) = ENNReal.ofReal (Real.exp (-2 * y * b)) := by
        change (brownianPathLaw.map (brownianDriftSup b)) (Ioi y) = _
        rw [Measure.map_apply (measurable_brownianDriftSup b) measurableSet_Ioi]
        exact measure_brownianDriftSup_gt hb hy
      rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, hT]
    rw [cdf_eq_real, measureReal_def, hL, cdf_expMeasure_eq hrate, ite_eq_left hy.le,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith [mul_pos hy hb])))
        ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    congr 2
    ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hL : μ (Iic x) = 0 := by
      change (brownianPathLaw.map (brownianDriftSup b)) (Iic x) = _
      rw [Measure.map_apply (measurable_brownianDriftSup b) measurableSet_Iic]
      have hAE : (brownianDriftSup b ⁻¹' Iic x) =ᵐ[brownianPathLaw] (∅ : Set C(ℝ≥0, ℝ)) := by
        filter_upwards [ae_nonneg_brownianDriftSup hb] with p hp
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        exact not_le_of_gt (hx.trans_le hp)
      rw [measure_congr hAE, measure_empty]
    rw [cdf_eq_real, measureReal_def, hL, ENNReal.toReal_zero, cdf_expMeasure_eq hrate,
      ite_eq_right (not_le_of_gt hx)]
  · let q (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
    have hq0 : Tendsto q atTop (𝓝[Set.Ici (0 : ℝ)] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ (hq n).le)
    exact tendsto_nhds_unique (((cdf μ).right_continuous 0).tendsto.comp hq0 |>.congr fun n ↦ hpos (q n) (hq n))
      (((cdf (expMeasure (2 * b))).right_continuous 0).tendsto.comp hq0)
  · exact hpos x hx

/-- With drift `-b/2`, the all-time supremum has exponential rate `b`. -/
theorem hasLaw_brownianDriftSup_half_expMeasure {b : ℝ} (hb : 0 < b) :
    HasLaw (brownianDriftSup (b / 2)) (expMeasure b) brownianPathLaw := by
  have h := hasLaw_brownianDriftSup_expMeasure (show 0 < b / 2 by positivity)
  rwa [show 2 * (b / 2) = b by ring] at h

end HalfSpaceKPZ
