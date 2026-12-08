import AHPortCompat
import SixVertexJams.BrownianBridgeCutCovariance
import SixVertexJams.BridgeNonintersection
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weak continuity of actual nonintersecting bridges at separated endpoints
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

open SixVertexJams.Brownian

def nonintersectingUnitBridgeLaw {n : ℕ} (x y : strictChamber n) : ProbabilityMeasure (BridgeFamily n) :=
  ⟨nonintersectingUnitBridgeMeasure x.val y.val,
    nonintersectingUnitBridgeMeasure_isProbabilityMeasure x.property y.property⟩

private def crossingBridges (n : ℕ) : Set (BridgeFamily n) :=
  {p | ∃ (i j : Fin n) (t : UnitTime), i < j ∧ p j t < p i t}

private theorem isOpen_crossingBridges (n : ℕ) : IsOpen (crossingBridges n) := by
  have he : crossingBridges n = ⋃ (i : Fin n), ⋃ (j : Fin n), ⋃ (t : UnitTime), ⋃ (_ : i < j),
      {p : BridgeFamily n | p j t < p i t} := by
    ext p
    simp only [crossingBridges, mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨i, j, t, hij, h⟩ => ⟨i, j, t, hij, h⟩,
      fun ⟨i, j, t, hij, h⟩ => ⟨i, j, t, hij, h⟩⟩
  rw [he]
  have hev (i : Fin n) (t : UnitTime) : Continuous (fun p : BridgeFamily n => p i t) :=
    (continuous_eval_const (x := t)).comp (continuous_apply i)
  exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun t =>
    isOpen_iUnion fun _ => isOpen_lt (hev j t) (hev i t)

private theorem crossingBridges_not_mem_strict {n : ℕ} {p : BridgeFamily n}
    (hp : p ∈ crossingBridges n) : p ∉ strictlyOrderedBridges n := by
  rintro hA
  obtain ⟨i, j, t, hij, hc⟩ := hp
  exact (hA t hij).asymm hc

private def centeredBridgeFamily (n : ℕ) : Measure (BridgeFamily n) :=
  Measure.pi fun _ => brownianUnitBridgeMeasure

private instance (n : ℕ) : IsProbabilityMeasure (centeredBridgeFamily n) := by
  unfold centeredBridgeFamily
  infer_instance

private def shiftBridgeFamily {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ))
    (p : BridgeFamily n) : BridgeFamily n := fun i => p i + unitChord (z.1 i) (z.2 i)

private theorem continuous_shiftBridgeFamily {n : ℕ} :
    Continuous (fun a : ((Fin n → ℝ) × (Fin n → ℝ)) × BridgeFamily n => shiftBridgeFamily a.1 a.2) := by
  apply continuous_pi
  intro i
  have hX : Continuous (fun a : ((Fin n → ℝ) × (Fin n → ℝ)) × BridgeFamily n => a.1.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_fst)
  have hY : Continuous (fun a : ((Fin n → ℝ) × (Fin n → ℝ)) × BridgeFamily n => a.1.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have hC : Continuous (fun a : ((Fin n → ℝ) × (Fin n → ℝ)) × BridgeFamily n =>
      unitChord (a.1.1 i) (a.1.2 i)) := continuous_unitChord.comp (hX.prodMk hY)
  exact ((continuous_apply i).comp continuous_snd).add hC

private theorem continuous_shiftBridgeFamily_fixed {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    Continuous (shiftBridgeFamily z) :=
  continuous_shiftBridgeFamily.comp (continuous_const.prodMk continuous_id)

private theorem independentUnitBridges_eq_shift {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    independentUnitBridges z.1 z.2 = (centeredBridgeFamily n).map (shiftBridgeFamily z) := by
  have hT (i : Fin n) : Measurable (fun p : UnitPath => p + unitChord (z.1 i) (z.2 i)) :=
    measurable_id.add measurable_const
  letI (i : Fin n) : IsProbabilityMeasure (brownianUnitBridgeMeasure.map (fun p =>
      p + unitChord (z.1 i) (z.2 i))) := Measure.isProbabilityMeasure_map (hT i).aemeasurable
  exact (Measure.pi_map_pi (f := fun i => fun p => p + unitChord (z.1 i) (z.2 i))
    (fun i => (hT i).aemeasurable)).symm

theorem continuous_orderedHeatRatio_at_one {n : ℕ} :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => orderedHeatRatio 1 z.1 z.2) := by
  have hDet : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (heatMatrix 1 z.1 z.2).det) :=
    continuous_heatDet_comp continuous_fst continuous_snd
  unfold orderedHeatRatio
  apply hDet.div
  · apply continuous_finsetProd
    intro i _
    unfold heatDensity
    fun_prop
  · intro z
    exact (diagonalHeatProduct_pos zero_lt_one z.1 z.2).ne'

/-- The path law is continuous as long as both endpoint vectors are strictly ordered. -/
theorem continuous_nonintersectingUnitBridgeLaw {n : ℕ} :
    Continuous (fun z : strictChamber n × strictChamber n => nonintersectingUnitBridgeLaw z.1 z.2) := by
  let A := strictlyOrderedBridges n
  let V := crossingBridges n
  let C (z : strictChamber n × strictChamber n) : (Fin n → ℝ) × (Fin n → ℝ) :=
    (z.1.val, z.2.val)
  have hC : Continuous C := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro z
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  have hA := isOpen_strictlyOrderedBridges n
  have hV := isOpen_crossingBridges n
  let F (w : strictChamber n × strictChamber n) (p : BridgeFamily n) :=
    A.indicator (fun q => (f q : ℝ≥0∞)) (shiftBridgeFamily (C w) p)
  have hF (w : strictChamber n × strictChamber n) : Measurable (F w) :=
    (f.continuous.measurable.coe_nnreal_ennreal.indicator hA.measurableSet).comp
      (continuous_shiftBridgeFamily_fixed (C w)).measurable
  have hF_bound (w : strictChamber n × strictChamber n) (p : BridgeFamily n) :
      F w p ≤ (nndist f 0 : ℝ≥0∞) := by
    by_cases hp : shiftBridgeFamily (C w) p ∈ A
    · unfold F
      rw [Set.indicator_of_mem hp]
      exact ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f _)
    · unfold F
      rw [Set.indicator_of_notMem hp]
      exact zero_le
  have hGood : ∀ᵐ p ∂centeredBridgeFamily n,
      shiftBridgeFamily (C z) p ∈ A ∨ shiftBridgeFamily (C z) p ∈ V := by
    have h := ae_strictlyOrderedBridges_or_crossing
      (show StrictMono (C z).1 from z.1.property) (show StrictMono (C z).2 from z.2.property)
    change ∀ᵐ p ∂independentUnitBridges (C z).1 (C z).2, p ∈ A ∨ p ∈ V at h
    rw [independentUnitBridges_eq_shift (C z)] at h
    exact (ae_map_iff (continuous_shiftBridgeFamily_fixed (C z)).measurable.aemeasurable
      (hA.union hV).measurableSet).mp h
  have hPoint : ∀ᵐ p ∂centeredBridgeFamily n,
      Tendsto (fun w => F w p) (𝓝 z) (𝓝 (F z p)) := by
    filter_upwards [hGood] with p hp
    have hc : Continuous (fun w => shiftBridgeFamily (C w) p) :=
      continuous_shiftBridgeFamily.comp (hC.prodMk continuous_const)
    rcases hp with hp | hp
    · have hMem : ∀ᶠ w in 𝓝 z, shiftBridgeFamily (C w) p ∈ A :=
        hc.continuousAt.eventually (hA.mem_nhds hp)
      have he : (fun w => F w p) =ᶠ[𝓝 z] (fun w => (f (shiftBridgeFamily (C w) p) : ℝ≥0∞)) :=
        hMem.mono fun w hw => Set.indicator_of_mem hw _
      rw [show F z p = _ from Set.indicator_of_mem hp _]
      exact ((ENNReal.continuous_coe.comp (f.continuous.comp hc)).tendsto z).congr' he.symm
    · have hMem : ∀ᶠ w in 𝓝 z, shiftBridgeFamily (C w) p ∈ V :=
        hc.continuousAt.eventually (hV.mem_nhds hp)
      have he : (fun w => F w p) =ᶠ[𝓝 z] (fun _ => 0) :=
        hMem.mono fun w hw => Set.indicator_of_notMem (crossingBridges_not_mem_strict hw) _
      rw [show F z p = 0 from Set.indicator_of_notMem (crossingBridges_not_mem_strict hp) _]
      exact tendsto_const_nhds.congr' he.symm
  have hD := tendsto_lintegral_filter_of_dominated_convergence (μ := centeredBridgeFamily n)
    (bound := fun _ => (nndist f 0 : ℝ≥0∞)) (Eventually.of_forall hF)
    (Eventually.of_forall fun w => ae_of_all _ (hF_bound w))
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_ne_top) hPoint
  let Z (w : strictChamber n × strictChamber n) := ENNReal.ofReal (orderedHeatRatio 1 (C w).1 (C w).2)
  have hZ : Continuous Z := ENNReal.continuous_ofReal.comp (continuous_orderedHeatRatio_at_one.comp hC)
  have hZ₀ : Z z ≠ 0 := by
    unfold Z
    rw [← independentUnitBridges_nonintersection (show StrictMono (C z).1 from z.1.property)
      (show StrictMono (C z).2 from z.2.property)]
    exact (independentUnitBridges_nonintersection_pos z.1.property z.2.property).ne'
  have hZt : Z z ≠ ∞ := ENNReal.ofReal_ne_top
  have he (w : strictChamber n × strictChamber n) :
      (∫⁻ p, (f p : ℝ≥0∞) ∂nonintersectingUnitBridgeMeasure w.1.val w.2.val) =
      (Z w)⁻¹ * (∫⁻ p, F w p ∂centeredBridgeFamily n) := by
    rw [nonintersectingUnitBridgeMeasure, lintegral_smul_measure, smul_eq_mul,
      independentUnitBridges_nonintersection w.1.property w.2.property, ← lintegral_indicator hA.measurableSet]
    rw [show independentUnitBridges w.1.val w.2.val =
      (centeredBridgeFamily n).map (shiftBridgeFamily (C w)) from independentUnitBridges_eq_shift (C w),
      lintegral_map (f.continuous.measurable.coe_nnreal_ennreal.indicator hA.measurableSet)
        (continuous_shiftBridgeFamily_fixed (C w)).measurable]
  change Tendsto (fun w : strictChamber n × strictChamber n =>
    ∫⁻ p, (f p : ℝ≥0∞) ∂nonintersectingUnitBridgeMeasure w.1.val w.2.val) (𝓝 z)
    (𝓝 (∫⁻ p, (f p : ℝ≥0∞) ∂nonintersectingUnitBridgeMeasure z.1.val z.2.val))
  simp only [he]
  exact ENNReal.Tendsto.mul ((hZ.tendsto z).inv)
    (Or.inl (ENNReal.inv_ne_zero.2 hZt)) hD (Or.inr (ENNReal.inv_ne_top.2 hZ₀))

end

end SixVertexJams.Dyson
