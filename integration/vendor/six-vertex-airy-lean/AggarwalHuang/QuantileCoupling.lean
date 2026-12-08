import AHPortCompat
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measurable scalar quantile couplings

Using a single uniform variable for both quantiles gives a coupling with
both the stochastic order and its shifted upper bound. The construction
also applies to a measurable family of scalar marginal laws.
-/

namespace AggarwalHuang

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The uniform seed stays strictly between zero and one. -/
abbrev QuantileSeed := Ioo (0 : ℝ) 1

private def quantileLevel (μ : Measure ℝ) (u : QuantileSeed) : Set ℝ :=
  {x | (u : ℝ) ≤ cdf μ x}

/-- The leftmost height at which the distribution function reaches the
given uniform seed. -/
def distributionQuantile (μ : Measure ℝ) (u : QuantileSeed) : ℝ :=
  sInf (quantileLevel μ u)

private theorem quantileLevel_nonempty (μ : Measure ℝ) (u : QuantileSeed) :
    (quantileLevel μ u).Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_order.mp (tendsto_cdf_atTop μ)).1 _ u.2.2).exists
  exact ⟨x, hx.le⟩

private theorem quantileLevel_bddBelow (μ : Measure ℝ) (u : QuantileSeed) :
    BddBelow (quantileLevel μ u) := by
  obtain ⟨a, ha⟩ := ((tendsto_order.mp (tendsto_cdf_atBot μ)).2 _ u.2.1).exists
  refine ⟨a, fun x hx => ?_⟩
  by_contra! hxa
  exact not_lt_of_ge hx (((monotone_cdf μ) hxa.le).trans_lt ha)

private theorem le_cdf_at_distributionQuantile (μ : Measure ℝ) (u : QuantileSeed) :
    (u : ℝ) ≤ cdf μ (distributionQuantile μ u) := by
  let q := distributionQuantile μ u
  have hRight : ContinuousWithinAt (cdf μ) (Ioi q) q :=
    ((cdf μ).right_continuous q).mono Ioi_subset_Ici_self
  apply ge_of_tendsto hRight
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt (quantileLevel_nonempty μ u) ht
  exact (show (u : ℝ) ≤ cdf μ x from hx).trans (monotone_cdf μ hxt.le)

theorem distributionQuantile_le_iff (μ : Measure ℝ) (u : QuantileSeed) (x : ℝ) :
    distributionQuantile μ u ≤ x ↔ (u : ℝ) ≤ cdf μ x :=
  ⟨fun h => (le_cdf_at_distributionQuantile μ u).trans (monotone_cdf μ h),
    fun h => csInf_le (quantileLevel_bddBelow μ u) h⟩

/-- The quantile is jointly measurable in the kernel parameter and the
uniform seed. -/
theorem measurable_distributionQuantile {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) [IsMarkovKernel κ] :
    Measurable (fun p : α × QuantileSeed => distributionQuantile (κ p.1) p.2) := by
  change @Measurable (α × QuantileSeed) ℝ _ (borel ℝ)
    (fun p => distributionQuantile (κ p.1) p.2)
  rw [borel_eq_generateFrom_Iic]
  apply measurable_generateFrom
  rintro _ ⟨x, rfl⟩
  have hCDF : Measurable (fun a => cdf (κ a) x) := by
    simpa only [cdf_eq_real, measureReal_def] using (κ.measurable_coe measurableSet_Iic).ennreal_toReal
  convert measurableSet_le (measurable_subtype_coe.comp measurable_snd)
    (hCDF.comp measurable_fst) using 1
  ext p
  exact distributionQuantile_le_iff (κ p.1) p.2 x

/-- Lebesgue measure on the open unit interval, viewed on the subtype. -/
def quantileUniform : Measure QuantileSeed :=
  (volume : Measure ℝ).comap Subtype.val

theorem quantileUniform_apply_le {p : ℝ} (_hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    quantileUniform {u | (u : ℝ) ≤ p} = ENNReal.ofReal p := by
  rw [quantileUniform, comap_subtype_coe_apply measurableSet_Ioo]
  have hSet : Subtype.val '' {u : QuantileSeed | (u : ℝ) ≤ p} = Ioc 0 p \ {1} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u.2.1, hu⟩, fun heq => (ne_of_lt u.2.2) heq⟩
    · rintro ⟨hx, hne⟩
      exact ⟨⟨x, hx.1, lt_of_le_of_ne (hx.2.trans hp₁) hne⟩, hx.2, rfl⟩
  rw [hSet, measure_diff_null (measure_singleton _), Real.volume_Ioc, sub_zero]

instance quantileUniform_isProbability : IsProbabilityMeasure quantileUniform := by
  constructor
  have hSet : {u : QuantileSeed | (u : ℝ) ≤ 1} = univ :=
    eq_univ_of_forall fun u => u.2.2.le
  rw [← hSet, quantileUniform_apply_le zero_le_one le_rfl, ENNReal.ofReal_one]

theorem distributionQuantile_map (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    quantileUniform.map (distributionQuantile μ) = μ := by
  have hMeas : Measurable (distributionQuantile μ) := by
    let κ : Kernel Unit ℝ := Kernel.const _ μ
    have hPair : Measurable (fun u : QuantileSeed => ((), u)) :=
      measurable_const.prodMk measurable_id
    have h := (measurable_distributionQuantile κ).comp hPair
    simpa [κ, Function.comp_def] using h
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hMeas measurableSet_Iic, ← ofReal_cdf μ x]
  have hSet : distributionQuantile μ ⁻¹' Iic x = {u : QuantileSeed | (u : ℝ) ≤ cdf μ x} := by
    apply Set.ext
    intro u
    exact distributionQuantile_le_iff μ u x
  rw [hSet, quantileUniform_apply_le (cdf_nonneg μ x) (cdf_le_one μ x)]

/-- If `cdf ν ≤ cdf μ` and shifting `ν` back by `d` reverses the order,
the common quantile lies between the two shifted heights. -/
theorem distributionQuantile_band {μ ν : Measure ℝ} {d : ℝ}
    (hOrder : ∀ x, cdf ν x ≤ cdf μ x) (hShift : ∀ x, cdf μ x ≤ cdf ν (x + d))
    (u : QuantileSeed) :
    distributionQuantile μ u ≤ distributionQuantile ν u ∧
      distributionQuantile ν u ≤ distributionQuantile μ u + d :=
  ⟨(distributionQuantile_le_iff _ _ _).mpr
    ((le_cdf_at_distributionQuantile ν u).trans (hOrder _)),
   (distributionQuantile_le_iff _ _ _).mpr
    ((le_cdf_at_distributionQuantile μ u).trans (hShift _))⟩

private def quantilePair {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) (p : α × QuantileSeed) : ℝ × ℝ :=
  (distributionQuantile (κ p.1) p.2, distributionQuantile (τ p.1) p.2)

private theorem measurable_quantilePair {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel τ] :
    Measurable (quantilePair κ τ) :=
  (measurable_distributionQuantile κ).prodMk (measurable_distributionQuantile τ)

/-- Parameter-dependent coupling using the same seed for both laws. -/
def quantileCouplingKernel {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) : Kernel α (ℝ × ℝ) :=
  (Kernel.id ×ₖ Kernel.const α quantileUniform).map (quantilePair κ τ)

theorem quantileCouplingKernel_apply {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel τ] (a : α) :
    quantileCouplingKernel κ τ a = quantileUniform.map
      (fun u => (distributionQuantile (κ a) u, distributionQuantile (τ a) u)) := by
  have hPair : Measurable (fun u : QuantileSeed => (a, u)) :=
    measurable_const.prodMk measurable_id
  rw [quantileCouplingKernel, Kernel.map_apply _ (measurable_quantilePair κ τ),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_quantilePair κ τ) hPair]
  rfl

set_option maxHeartbeats 1000000 in
private theorem measurable_quantilePairAt {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel τ] (a : α) :
    Measurable (fun u : QuantileSeed =>
      (distributionQuantile (κ a) u, distributionQuantile (τ a) u)) := by
  have hPair : Measurable (fun u : QuantileSeed => (a, u)) :=
    measurable_const.prodMk measurable_id
  change Measurable (quantilePair κ τ ∘ fun u => (a,u))
  exact (measurable_quantilePair κ τ).comp hPair

/-- Ordered distribution functions give ordered heights under the shared seed. -/
theorem ae_quantileCouplingKernel_le_of_cdf {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel τ] (a : α)
    (hOrder : ∀ x, cdf (τ a) x ≤ cdf (κ a) x) :
    ∀ᵐ p ∂quantileCouplingKernel κ τ a, p.1 ≤ p.2 := by
  rw [quantileCouplingKernel_apply]
  apply (ae_map_iff (measurable_quantilePairAt κ τ a).aemeasurable
    (measurableSet_le measurable_fst measurable_snd)).mpr
  exact ae_of_all _ fun u => (distributionQuantile_le_iff _ _ _).mpr
    ((le_cdf_at_distributionQuantile (τ a) u).trans (hOrder _))

instance quantileCouplingKernel_isMarkov {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel τ] :
    IsMarkovKernel (quantileCouplingKernel κ τ) := by
  constructor
  intro a
  rw [quantileCouplingKernel_apply]
  exact Measure.isProbabilityMeasure_map (measurable_quantilePairAt κ τ a).aemeasurable

theorem quantileCouplingKernel_fst {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel τ] (a : α) :
    (quantileCouplingKernel κ τ a).fst = κ a := by
  rw [quantileCouplingKernel_apply, Measure.fst,
    Measure.map_map measurable_fst
      (measurable_quantilePairAt κ τ a)]
  exact distributionQuantile_map _

theorem quantileCouplingKernel_snd {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel τ] (a : α) :
    (quantileCouplingKernel κ τ a).snd = τ a := by
  rw [quantileCouplingKernel_apply, Measure.snd,
    Measure.map_map measurable_snd
      (measurable_quantilePairAt κ τ a)]
  exact distributionQuantile_map _

theorem ae_quantileCouplingKernel_mem_band {α : Type*} [MeasurableSpace α]
    (κ τ : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel τ] (a : α) {d : ℝ}
    (hOrder : ∀ x, cdf (τ a) x ≤ cdf (κ a) x)
    (hShift : ∀ x, cdf (κ a) x ≤ cdf (τ a) (x + d)) :
    ∀ᵐ p ∂quantileCouplingKernel κ τ a, p.1 ≤ p.2 ∧ p.2 ≤ p.1 + d := by
  have hBand : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + d} :=
    (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const d))
  rw [quantileCouplingKernel_apply]
  exact (ae_map_iff (measurable_quantilePairAt κ τ a).aemeasurable hBand).mpr
    (ae_of_all _ (distributionQuantile_band hOrder hShift))

theorem cdf_map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ] (d x : ℝ) :
    cdf (μ.map (fun y => y + d)) (x + d) = cdf μ x := by
  have hm : Measurable (fun y : ℝ => y + d) := measurable_id.add_const _
  letI : IsProbabilityMeasure (μ.map (fun y => y + d)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hm measurableSet_Iic]
  have hSet : (fun y : ℝ => y + d) ⁻¹' Iic (x + d) = Iic x := by
    ext y
    exact add_le_add_iff_right d
  rw [hSet]

end

end AggarwalHuang
