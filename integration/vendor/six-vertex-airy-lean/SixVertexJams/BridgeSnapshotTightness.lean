import SixVertexJams.BridgeInteriorMarginal
import SixVertexJams.SeparatedBridgeContinuity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Uniform strict compact sets for interior Brownian bridge snapshots
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

open SixVertexJams.Brownian

/-- Weak convergence to a law supported in an open set supplies compact
subsets of that open set with arbitrarily large mass. -/
theorem exists_eventually_compact_subset_open {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {V : Set X} (hV : IsOpen V) (hFull : (μ : Measure X) V = 1)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ K, IsCompact K ∧ K ⊆ V ∧ ∀ᶠ j in atTop, (μs j : Measure X) Kᶜ ≤ ε := by
  have hT : 1 - ε < (μ : Measure X) V := by
    rw [hFull]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
  obtain ⟨L, hL, hLc, hLμ⟩ :=
    hV.measurableSet.exists_lt_isCompact_of_ne_top (measure_ne_top (μ : Measure X) V) hT
  obtain ⟨U, hU, hLU, hUV, hUc⟩ := exists_open_between_and_isCompact_closure hLc hV hL
  refine ⟨closure U, hUc, hUV, ?_⟩
  have hP := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hU
  filter_upwards [eventually_lt_of_lt_liminf ((hLμ.trans_le (measure_mono hLU)).trans_le hP)] with k hk
  have hG : 1 - ε ≤ (μs k : Measure X) (closure U) := hk.le.trans (measure_mono subset_closure)
  rw [prob_compl_eq_one_sub isClosed_closure.measurableSet]
  exact (tsub_le_tsub_left hG 1).trans_eq (ENNReal.sub_sub_cancel ENNReal.one_ne_top hε₁)

def rationalBridgeSnapshotLaw {n : ℕ} (a b : ℕ) (x y : strictChamber n) :
    ProbabilityMeasure (Fin n → ℝ) :=
  (nonintersectingUnitBridgeLaw x y).map
    (observeBridgeFamily (rationalBridgeTime a b))

/-- Actual snapshots of nonintersecting bridges converge when the endpoints coalesce. -/
theorem tendsto_rationalBridgeSnapshotLaw {n : ℕ} (a b : ℕ)
    {xs ys : ℕ → strictChamber n} {x y : closedChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val)) :
    Tendsto (fun k => rationalBridgeSnapshotLaw a b (xs k) (ys k)) atTop
      (𝓝 (dysonBridgeMarginalLaw (rationalBridgeTime_pos a b)
        (sub_pos.mpr (rationalBridgeTime_lt_one a b)) x y)) := by
  let xt (k : ℕ) : closedChamber n := ⟨(xs k).val, (xs k).property.monotone⟩
  let yt (k : ℕ) : closedChamber n := ⟨(ys k).val, (ys k).property.monotone⟩
  have hxt : Tendsto xt atTop (𝓝 x) := tendsto_subtype_rng.mpr hx
  have hyt : Tendsto yt atTop (𝓝 y) := tendsto_subtype_rng.mpr hy
  have h := (continuous_dysonBridgeMarginalLaw (rationalBridgeTime_pos a b)
    (sub_pos.mpr (rationalBridgeTime_lt_one a b))).continuousAt.tendsto.comp (hxt.prodMk_nhds hyt)
  apply h.congr
  intro k
  apply Subtype.ext
  exact (nonintersectingUnitBridgeMeasure_map_rationalTime (xs k).property (ys k).property a b).symm

theorem exists_eventually_compact_rationalBridgeSnapshots {n : ℕ} (a b : ℕ)
    {xs ys : ℕ → strictChamber n} {x y : closedChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val))
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ strictChamber n ∧ ∀ᶠ j in atTop,
      (nonintersectingUnitBridgeMeasure (xs j).val (ys j).val)
        ((observeBridgeFamily (rationalBridgeTime a b)) ⁻¹' Kᶜ) ≤ ε := by
  let s := (rationalBridgeTime a b : ℝ)
  let μ := dysonBridgeMarginalLaw (rationalBridgeTime_pos a b)
    (sub_pos.mpr (rationalBridgeTime_lt_one a b)) x y
  have hμ : (μ : Measure (Fin n → ℝ)) (strictChamber n) = 1 :=
    (mem_ae_iff_prob_eq_one (isOpen_strictChamber n).measurableSet).mp
      (dysonBridgeMarginalMeasure_strict_ae s (1 - s) x y)
  obtain ⟨K, hK, hSub, hKtail⟩ := exists_eventually_compact_subset_open
    (tendsto_rationalBridgeSnapshotLaw a b hx hy) (isOpen_strictChamber n) hμ hε hε₁
  refine ⟨K, hK, hSub, ?_⟩
  filter_upwards [hKtail] with j hj
  change ((nonintersectingUnitBridgeMeasure (xs j).val (ys j).val).map
    (observeBridgeFamily (rationalBridgeTime a b))) Kᶜ ≤ ε at hj
  rwa [Measure.map_apply (continuous_observeBridgeFamily _).measurable hK.isClosed.measurableSet.compl] at hj

end

end SixVertexJams.Dyson
