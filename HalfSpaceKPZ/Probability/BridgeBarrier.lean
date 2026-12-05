module

public import HalfSpaceKPZ.Probability.ReflectionPrinciple
public import HalfSpaceKPZ.Heat.Kernels
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bridge barrier event and its disintegration over the Brownian endpoint -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- The centered bridge coordinate function on the interval ending at `T`. -/
@[expose] noncomputable def brownianCenteredBridge (T : ℝ≥0) (p : C(ℝ≥0, ℝ))
    (t : Iic T) : ℝ := centeredBridge T (fun r (q : C(ℝ≥0, ℝ)) ↦ q r) t p

theorem measurable_brownianCenteredBridge (T : ℝ≥0) : Measurable (brownianCenteredBridge T) := by
  apply Measurable.of_eval
  intro t
  change Measurable (fun p : C(ℝ≥0, ℝ) ↦ p (t : ℝ≥0) - ((t : ℝ≥0) : ℝ) / (T : ℝ) * p T)
  exact (ContinuousMap.measurable_eval (Y := ℝ) (t : ℝ≥0)).sub
    ((ContinuousMap.measurable_eval (Y := ℝ) T).const_mul _)

/-- The law of the centered bridge, indexed by the times in `[0,T]`. -/
@[expose] noncomputable def brownianCenteredBridgeLaw (T : ℝ≥0) : Measure (Iic T → ℝ) :=
  brownianPathLaw.map (brownianCenteredBridge T)

instance (T : ℝ≥0) : IsProbabilityMeasure (brownianCenteredBridgeLaw T) where
  measure_univ := by
    rw [brownianCenteredBridgeLaw, Measure.map_apply (measurable_brownianCenteredBridge T)
      MeasurableSet.univ, preimage_univ, measure_univ]

/-- The endpoint and the entire centered bridge have a product law. -/
theorem map_brownianEndpoint_centeredBridge {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ (p T, brownianCenteredBridge T p)) =
      (gaussianReal 0 T).prod (brownianCenteredBridgeLaw T) := by
  have h := (indepFun_centeredBridge_endpoint isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
    hT.ne').symm
  change IndepFun (fun p : C(ℝ≥0, ℝ) ↦ p T) (brownianCenteredBridge T) brownianPathLaw at h
  rw [indepFun_iff_map_prod_eq_prod_map_map (ContinuousMap.measurable_eval T).aemeasurable
    (measurable_brownianCenteredBridge T).aemeasurable,
    (isBrownianReal_eval_brownianPathLaw.hasLaw_eval T).map_eq] at h
  exact h

private noncomputable def reflectionGridIndex {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n)) : Iic T :=
  ⟨reflectionGrid T n k, (reflectionGrid_lt_terminal hT k.isLt).le⟩

/-- The barrier event for a bridge with endpoint `y`, expressed on countably many
times so that it is measurable on the cylinder space. -/
def bridgeCrossingSet (a : ℝ) {T : ℝ≥0} (hT : 0 < T) : Set (ℝ × (Iic T → ℝ)) :=
  ⋃ n : ℕ, ⋃ k : Fin (2 ^ n), {p | a < p.2 (reflectionGridIndex hT n k) +
    (reflectionGrid T n k : ℝ) / (T : ℝ) * p.1}

theorem measurableSet_bridgeCrossingSet (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    MeasurableSet (bridgeCrossingSet a hT) := by
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
  apply measurableSet_lt measurable_const
  simpa only [Function.comp_def, Pi.add_def] using
    (((measurable_pi_apply (reflectionGridIndex hT n k)).comp measurable_snd).add
      (measurable_fst.const_mul ((reflectionGrid T n k : ℝ) / (T : ℝ))))

/-- Crossing probability for the bridge whose initial point is zero and terminal point is `y`. -/
@[expose] noncomputable def bridgeCrossingChance (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (y : ℝ) : ℝ≥0∞ :=
  brownianCenteredBridgeLaw T ((Prod.mk y) ⁻¹' bridgeCrossingSet a hT)

theorem measurable_bridgeCrossingChance (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Measurable (bridgeCrossingChance a hT) :=
  measurable_measure_prodMk_left (measurableSet_bridgeCrossingSet a hT)

theorem monotone_bridgeCrossingChance (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Monotone (bridgeCrossingChance a hT) := by
  intro x y hxy
  apply measure_mono
  intro p hp
  obtain ⟨n, hn⟩ := mem_iUnion.mp hp
  obtain ⟨k, hk⟩ := mem_iUnion.mp hn
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, ?_⟩⟩
  change a < p (reflectionGridIndex hT n k) + (reflectionGrid T n k : ℝ) / (T : ℝ) * x at hk
  change a < p (reflectionGridIndex hT n k) + (reflectionGrid T n k : ℝ) / (T : ℝ) * y
  exact hk.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (by positivity)))

private theorem mem_bridgeCrossingSet_endpoint_iff (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : C(ℝ≥0, ℝ)) : (p T, brownianCenteredBridge T p) ∈ bridgeCrossingSet a hT ↔
      p ∈ brownianCrossingBefore a T := by
  rw [mem_brownianCrossingBefore_iff hT]
  have hval (n : ℕ) (k : Fin (2 ^ n)) :
      brownianCenteredBridge T p (reflectionGridIndex hT n k) +
        (reflectionGrid T n k : ℝ) / (T : ℝ) * p T = p (reflectionGrid T n k) := by
    change p (reflectionGrid T n k) - (reflectionGrid T n k : ℝ) / (T : ℝ) * p T + _ = _
    exact sub_add_cancel _ _
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hn
    exact ⟨n, k, k.isLt, by exact hk.trans_eq (hval n k)⟩
  · rintro ⟨n, k, hk, ha⟩
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩⟩
    exact ha.trans_eq (hval n ⟨k, hk⟩).symm

/-- Disintegration of the joint crossing and endpoint event into bridge
crossing probabilities against the Gaussian endpoint law. -/
theorem setLIntegral_bridgeCrossingChance (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ y in s, bridgeCrossingChance a hT y ∂gaussianReal 0 T) =
      brownianPathLaw (brownianCrossingBefore a T ∩ {p | p T ∈ s}) := by
  let A : Set (ℝ × (Iic T → ℝ)) := bridgeCrossingSet a hT ∩ (Prod.fst ⁻¹' s)
  have hA : MeasurableSet A := (measurableSet_bridgeCrossingSet a hT).inter (measurable_fst hs)
  have hF : Measurable (fun p : C(ℝ≥0, ℝ) ↦ (p T, brownianCenteredBridge T p)) :=
    (ContinuousMap.measurable_eval T).prodMk (measurable_brownianCenteredBridge T)
  have hP : (fun p : C(ℝ≥0, ℝ) ↦ (p T, brownianCenteredBridge T p)) ⁻¹' A =
      brownianCrossingBefore a T ∩ {p | p T ∈ s} := by
    ext p
    change ((p T, brownianCenteredBridge T p) ∈ bridgeCrossingSet a hT ∧ p T ∈ s) ↔
      (p ∈ brownianCrossingBefore a T ∧ p T ∈ s)
    rw [mem_bridgeCrossingSet_endpoint_iff a hT]
  rw [← hP, ← Measure.map_apply hF hA, map_brownianEndpoint_centeredBridge hT,
    Measure.prod_apply hA, ← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy]
    have hEq : Prod.mk y ⁻¹' bridgeCrossingSet a hT = Prod.mk y ⁻¹' A := by
      ext p
      change (y, p) ∈ bridgeCrossingSet a hT ↔ (y, p) ∈ bridgeCrossingSet a hT ∧ y ∈ s
      simp only [hy, and_true]
    change brownianCenteredBridgeLaw T (Prod.mk y ⁻¹' bridgeCrossingSet a hT) = _
    rw [hEq]
  · rw [indicator_of_notMem hy]
    rw [show (Prod.mk y ⁻¹' A) = ∅ by
      ext p
      change ((y, p) ∈ bridgeCrossingSet a hT ∧ y ∈ s) ↔ False
      simp only [hy, and_false], measure_empty]

/-- Shifting a Gaussian mean is equivalent to multiplying the centered Gaussian law
by the usual exponential density. -/
theorem gaussianReal_mean_eq_withDensity (m : ℝ) {T : ℝ≥0} (hT : T ≠ 0) :
    gaussianReal m T = (gaussianReal 0 T).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp ((m * y - m ^ 2 / 2) / (T : ℝ)))) := by
  let e (y : ℝ) := Real.exp ((m * y - m ^ 2 / 2) / (T : ℝ))
  have hm : Measurable (fun y ↦ ENNReal.ofReal (e y)) := by dsimp [e]; fun_prop
  rw [gaussianReal_of_var_ne_zero _ hT, gaussianReal_of_var_ne_zero _ hT,
    ← withDensity_mul _ (measurable_gaussianPDF 0 T) hm]
  congr 1
  funext y
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  have heq₁ : y + (-m / (T : ℝ)) * T = y - m := by rw [div_mul_cancel₀ _ ht, sub_eq_add_neg]
  have heq₂ : -(-m / (T : ℝ)) * y - (-m / (T : ℝ)) ^ 2 * T / 2 =
      (m * y - m ^ 2 / 2) / (T : ℝ) := by field_simp
  have h := heatKernel_add_drift hT y (-m / (T : ℝ))
  rw [heq₁, heq₂] at h
  change gaussianPDF m T y = gaussianPDF 0 T y * ENNReal.ofReal (e y)
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simpa only [heatKernel, gaussianPDFReal, sub_zero, e, mul_comm] using h

private theorem ae_bridgeCrossingChance_eq {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    bridgeCrossingChance a hT =ᵐ[(volume : Measure ℝ).restrict (Iio a)]
      fun y ↦ ENNReal.ofReal (Real.exp (2 * a * (y - a) / (T : ℝ))) := by
  let e (y : ℝ) := ENNReal.ofReal (Real.exp (2 * a * (y - a) / (T : ℝ)))
  have hm : Measurable e := by dsimp [e]; fun_prop
  have hmle : bridgeCrossingChance a hT =ᵐ[(gaussianReal 0 T).restrict (Iio a)] e := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_bridgeCrossingChance a hT) hm
      fun s hs _ ↦ ?_
    rw [Measure.restrict_restrict hs, setLIntegral_bridgeCrossingChance a hT (hs.inter measurableSet_Iio),
      brownian_reflection_crossing_terminal_set ha hT (hs.inter measurableSet_Iio) inter_subset_right,
      gaussianReal_mean_eq_withDensity (2 * a) hT.ne', withDensity_apply _ (hs.inter measurableSet_Iio)]
    apply lintegral_congr
    intro y
    congr 2
    ring
  rw [gaussianReal_of_var_ne_zero _ hT.ne', restrict_withDensity measurableSet_Iio,
    Filter.EventuallyEq, ae_withDensity_iff (measurable_gaussianPDF 0 T)] at hmle
  exact hmle.mono fun y hy ↦ hy (gaussianPDF_pos 0 hT.ne' y).ne'

private theorem exists_eq_in_Ioo_of_ae_eq {q e : ℝ → ℝ≥0∞} {a b c : ℝ} (hbc : b < c) (hca : c ≤ a)
    (h : q =ᵐ[(volume : Measure ℝ).restrict (Iio a)] e) : ∃ y ∈ Ioo b c, q y = e y := by
  have hsub : Ioo b c ⊆ Iio a := fun y hy ↦ (show y < c from hy.2).trans_le hca
  have hm : (volume : Measure ℝ).restrict (Ioo b c) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbc)).ne'
  have : (ae ((volume : Measure ℝ).restrict (Ioo b c))).NeBot := ae_neBot.2 hm
  have h' : q =ᵐ[(volume : Measure ℝ).restrict (Ioo b c)] e :=
    ae_mono (Measure.restrict_mono hsub le_rfl) h
  exact ((ae_restrict_mem measurableSet_Ioo).and h').exists

private theorem eq_of_monotone_of_continuous_ae_eq_Iio {q e : ℝ → ℝ≥0∞} {a y : ℝ}
    (hq : Monotone q) (he : Continuous e) (hf : q =ᵐ[(volume : Measure ℝ).restrict (Iio a)] e)
    (hy : y < a) : q y = e y := by
  apply le_antisymm
  · by_contra! hl
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (he.continuousAt.tendsto (Iio_mem_nhds hl))
    have hh : y < min a (y + δ) := lt_min hy (lt_add_of_pos_right _ hδ)
    obtain ⟨z, hz, hez⟩ := exists_eq_in_Ioo_of_ae_eq hh (min_le_left _ _) hf
    have hz' : z ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
      linarith only [hz.2.trans_le (min_le_right a (y + δ))]
    exact (not_lt_of_ge ((hq hz.1.le).trans_eq hez)) (hball hz')
  · by_contra! hl
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (he.continuousAt.tendsto (Ioi_mem_nhds hl))
    obtain ⟨z, hz, hez⟩ := exists_eq_in_Ioo_of_ae_eq (sub_lt_self y hδ) hy.le hf
    have hz' : z ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2.le)]
      linarith only [hz.1]
    exact (not_lt_of_ge (hez.symm.trans_le (hq hz.2.le))) (hball hz')

/-- The free bridge upper-barrier crossing probability for any endpoint below the barrier. -/
theorem bridgeCrossingChance_eq {a y : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) (hy : y < a) :
    bridgeCrossingChance a hT y = ENNReal.ofReal (Real.exp (2 * a * (y - a) / (T : ℝ))) :=
  eq_of_monotone_of_continuous_ae_eq_Iio (monotone_bridgeCrossingChance a hT)
    (ENNReal.continuous_ofReal.comp (by fun_prop))
    (ae_bridgeCrossingChance_eq ha hT) hy

/-- Evaluate the continuous bridge obtained from a Brownian path by subtracting its
endpoint and adding the prescribed affine interpolation. -/
@[expose] noncomputable def brownianBridgePath (T : ℝ≥0) (x y : ℝ) (p : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) where
  toFun t := bridge T x y (fun s (f : C(ℝ≥0, ℝ)) ↦ f s) t p
  continuous_toFun := by unfold bridge centeredBridge; fun_prop

theorem mem_brownianBridgePath_crossing_iff {a y : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (p : C(ℝ≥0, ℝ)) : brownianBridgePath T 0 y p ∈ brownianCrossingBefore a T ↔
      (y, brownianCenteredBridge T p) ∈ bridgeCrossingSet a hT := by
  let q := brownianBridgePath T 0 y p
  change q ∈ _ ↔ _
  rw [mem_brownianCrossingBefore_iff hT]
  have hEq (n : ℕ) (k : Fin (2 ^ n)) :
      q (reflectionGrid T n k) = brownianCenteredBridge T p (reflectionGridIndex hT n k) +
        (reflectionGrid T n k : ℝ) / (T : ℝ) * y := by
    change centeredBridge T _ _ p + (0 + (reflectionGrid T n k : ℝ) / (T : ℝ) * (y - 0)) = _
    simp only [zero_add, sub_zero]
    rfl
  constructor
  · rintro ⟨n, k, hk, ha'⟩
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩⟩
    exact ha'.trans_eq (hEq n ⟨k, hk⟩)
  · intro hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hn
    exact ⟨n, k, k.isLt, hk.trans_eq (hEq n k).symm⟩

theorem bridgeCrossingChance_eq_measure_bridge_path (a y : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    bridgeCrossingChance a hT y =
      brownianPathLaw (brownianBridgePath T 0 y ⁻¹' brownianCrossingBefore a T) := by
  rw [bridgeCrossingChance, brownianCenteredBridgeLaw,
    Measure.map_apply (measurable_brownianCenteredBridge T)
      (measurable_prodMk_left (measurableSet_bridgeCrossingSet a hT))]
  congr 1
  ext p
  exact (mem_brownianBridgePath_crossing_iff hT p).symm

/-- In continuous time the bridge from zero to `y` crosses a positive barrier `a`
with the explicit Brownian-bridge probability. -/
theorem measure_bridge_crossing_before {a y : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) (hy : y < a) :
    brownianPathLaw {p | ∃ t < T, a < bridge T 0 y (fun r (q : C(ℝ≥0, ℝ)) ↦ q r) t p} =
      ENNReal.ofReal (Real.exp (2 * a * (y - a) / (T : ℝ))) := by
  have h := bridgeCrossingChance_eq_measure_bridge_path a y hT
  rw [bridgeCrossingChance_eq ha hT hy] at h
  exact h.symm

theorem bridgeCrossingChance_eq_one_of_lt {a y : ℝ} {T : ℝ≥0} (hT : 0 < T) (hy : a < y) :
    bridgeCrossingChance a hT y = 1 := by
  rw [bridgeCrossingChance_eq_measure_bridge_path a y hT]
  have hfull : brownianBridgePath T 0 y ⁻¹' brownianCrossingBefore a T = univ := by
    apply eq_univ_of_forall
    intro p
    change brownianBridgePath T 0 y p ∈ brownianCrossingBefore a T
    by_contra h
    have ht := terminal_le_of_not_crossing hT h
    change bridge T 0 y (fun t (q : C(ℝ≥0, ℝ)) ↦ q t) T p ≤ a at ht
    rw [bridge_at_duration hT.ne'] at ht
    exact (not_lt_of_ge ht) hy
  rw [hfull, measure_univ]

theorem measurable_brownianBridgePath (T : ℝ≥0) (x y : ℝ) : Measurable (brownianBridgePath T x y) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : C(ℝ≥0, ℝ) ↦
    p t - (t : ℝ) / (T : ℝ) * p T + (x + (t : ℝ) / (T : ℝ) * (y - x)))
  exact ((ContinuousMap.measurable_eval (Y := ℝ) t).sub
    ((ContinuousMap.measurable_eval (Y := ℝ) T).const_mul _)).add_const _

/-- Reflection in space preserves the canonical Brownian path measure. -/
theorem measurePreserving_neg_brownianPath :
    MeasurePreserving (fun p : C(ℝ≥0, ℝ) ↦ -p) brownianPathLaw brownianPathLaw := by
  have hm : Measurable (fun p : C(ℝ≥0, ℝ) ↦ -p) := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simpa only [neg_apply, Pi.neg_def] using (ContinuousMap.measurable_eval (Y := ℝ) t).neg
  refine ⟨hm, ?_⟩
  have : IsFiniteMeasure (brownianPathLaw.map (fun p : C(ℝ≥0, ℝ) ↦ -p)) :=
    brownianPathLaw.isFiniteMeasure_map _
  apply measure_eq_of_map_finset_eval_eq
  intro s
  have hs : Measurable (fun p : C(ℝ≥0, ℝ) ↦ s.restrict (⇑p)) := Measurable.of_eval
    fun t ↦ ContinuousMap.measurable_eval (Y := ℝ) (t : ℝ≥0)
  rw [Measure.map_map hs hm]
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  exact (hB.neg.hasLaw s).map_eq.trans (hB.hasLaw s).map_eq.symm

/-- The probability that the free bridge stays above the zero barrier. The
positive starting and ending heights are `x` and `y`. -/
theorem measure_brownianBridgePath_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw {p | ∀ t ≤ T, 0 ≤ brownianBridgePath T x y p t} =
      1 - ENNReal.ofReal (Real.exp (-2 * x * y / (T : ℝ))) := by
  let A := brownianBridgePath T 0 (x - y) ⁻¹' brownianCrossingBefore x T
  have hAm : MeasurableSet A := (measurable_brownianBridgePath T 0 (x - y))
    (measurableSet_brownianCrossingBefore x hT)
  have hEq : {p | ∀ t ≤ T, 0 ≤ brownianBridgePath T x y p t} =
      ((fun p : C(ℝ≥0, ℝ) ↦ -p) ⁻¹' A)ᶜ := by
    ext p
    change (∀ t ≤ T, 0 ≤ brownianBridgePath T x y p t) ↔
      ¬ (∃ t < T, x < brownianBridgePath T 0 (x - y) (-p) t)
    have hrel (t : ℝ≥0) : brownianBridgePath T 0 (x - y) (-p) t = x - brownianBridgePath T x y p t := by
      simp only [brownianBridgePath, ContinuousMap.coe_mk, bridge, centeredBridge,
        neg_apply, zero_add, sub_zero]
      ring
    constructor
    · intro h hneg
      obtain ⟨t, ht, hv⟩ := hneg
      rw [hrel] at hv
      linarith only [hv, h t ht.le]
    · intro h t ht
      rcases lt_or_eq_of_le ht with hlt | rfl
      · by_contra! hneg
        exact h ⟨t, hlt, by rw [hrel]; linarith only [hneg]⟩
      · exact (bridge_at_duration hT.ne' x y p).trans_ge hy.le
  rw [hEq, ← preimage_compl, ← Measure.map_apply measurePreserving_neg_brownianPath.measurable hAm.compl,
    measurePreserving_neg_brownianPath.map_eq, measure_compl hAm (measure_ne_top _ _), measure_univ]
  have h := measure_bridge_crossing_before hx hT (show x - y < x by linarith)
  change brownianPathLaw A = _ at h
  rw [h]
  congr 3
  ring

/-- The bridge from `x` to `y` with diffusion coefficient `σ ^ 2`. -/
@[expose] noncomputable def scaledBrownianBridgePath (σ : ℝ) (T : ℝ≥0) (x y : ℝ)
    (p : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  σ • brownianBridgePath T (x / σ) (y / σ) p

/-- Scaling the variance gives the free-bridge zero-barrier probability with
diffusion coefficient `σ ^ 2`. -/
theorem measure_scaledBrownianBridgePath_nonneg {σ x y : ℝ}
    (hσ : 0 < σ) (hx : 0 < x) (hy : 0 < y) {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw {p | ∀ t ≤ T, 0 ≤ scaledBrownianBridgePath σ T x y p t} =
      1 - ENNReal.ofReal (Real.exp (-2 * x * y / (σ ^ 2 * (T : ℝ)))) := by
  have hset : {p | ∀ t ≤ T, 0 ≤ scaledBrownianBridgePath σ T x y p t} =
      {p | ∀ t ≤ T, 0 ≤ brownianBridgePath T (x / σ) (y / σ) p t} := by
    ext p
    simp only [mem_ofPred_eq, scaledBrownianBridgePath, smul_apply, smul_eq_mul,
      mul_nonneg_iff_of_pos_left hσ]
  rw [hset, measure_brownianBridgePath_nonneg (div_pos hx hσ) (div_pos hy hσ) hT]
  congr 3
  have hT' : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  field_simp

/-- The survival function of the minimum of a Brownian bridge with
diffusion coefficient `σ ^ 2`, including barriers at or above the endpoints. -/
theorem measure_scaledBrownianBridgePath_ge {σ x y : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (b : ℝ) :
    brownianPathLaw {p | ∀ t ≤ T, b ≤ scaledBrownianBridgePath σ T x y p t} =
      if b < min x y then 1 - ENNReal.ofReal (Real.exp (-2*(x-b)*(y-b)/(σ^2*(T:ℝ)))) else 0 := by
  let A (a : ℝ) := {p | ∀ t ≤ T, a ≤ scaledBrownianBridgePath σ T x y p t}
  let q (a : ℝ) := 1 - ENNReal.ofReal (Real.exp (-2*(x-a)*(y-a)/(σ^2*(T:ℝ))))
  have hFormula (a : ℝ) (ha : a < min x y) : brownianPathLaw (A a) = q a := by
    have he : A a = {p | ∀ t ≤ T, 0 ≤ scaledBrownianBridgePath σ T (x-a) (y-a) p t} := by
      ext p
      have h (t : ℝ≥0) : scaledBrownianBridgePath σ T (x-a) (y-a) p t =
          scaledBrownianBridgePath σ T x y p t - a := by
        simp only [scaledBrownianBridgePath,smul_apply,smul_eq_mul,brownianBridgePath,
          ContinuousMap.coe_mk,bridge]
        field_simp
        ring
      simp only [A,mem_ofPred_eq,h,sub_nonneg]
    rw [he,measure_scaledBrownianBridgePath_nonneg hσ (sub_pos.mpr (ha.trans_le (min_le_left _ _)))
      (sub_pos.mpr (ha.trans_le (min_le_right _ _))) hT]
  change brownianPathLaw (A b) = if b < min x y then q b else 0
  split_ifs with hb
  · exact hFormula b hb
  · let v := min x y
    have hq : Continuous q := (ENNReal.continuous_sub_left (by simp : (1:ℝ≥0∞) ≠ ∞)).comp
      (ENNReal.continuous_ofReal.comp (by fun_prop))
    have hv : q v = 0 := by
      rcases min_cases x y with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [q,v,h]
    have hlim : Tendsto q (𝓝[<] v) (𝓝 0) := hv ▸ ((hq.tendsto v).mono_left nhdsWithin_le_nhds)
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin (a := v) (s := Iio v)] with a ha
    rw [← hFormula a ha]
    exact measure_mono fun p hp t ht ↦ (ha.le.trans (le_of_not_gt hb)).trans (hp t ht)

end HalfSpaceKPZ
