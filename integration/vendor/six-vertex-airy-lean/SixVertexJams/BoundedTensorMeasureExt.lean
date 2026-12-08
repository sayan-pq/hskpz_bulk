import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Product measure extensionality from continuous coordinate tests
-/

namespace SixVertexJams

open Set MeasureTheory BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

private def realTest {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ≥0) : X →ᵇ ℝ :=
  ⟨⟨fun x => (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩, f.map_bounded'⟩

/-- Products of nonnegative bounded continuous coordinate tests determine a finite measure. -/
theorem measure_ext_of_nonneg_boundedContinuous_tensor
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [HasOuterApproxClosed X] [HasOuterApproxClosed Y]
    {μ ν : Measure (X × Y)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∫ z, f z.1 * g z.2 ∂μ) = ∫ z, f z.1 * g z.2 ∂ν) : μ = ν := by
  have hTensor (f : X →ᵇ ℝ≥0) (g : Y →ᵇ ℝ≥0) :
      (∫⁻ z, (f z.1 : ℝ≥0∞) * (g z.2 : ℝ≥0∞) ∂μ) =
        ∫⁻ z, (f z.1 : ℝ≥0∞) * (g z.2 : ℝ≥0∞) ∂ν := by
    let F := realTest f
    let G := realTest g
    have hEq := h F G (fun _ => NNReal.zero_le_coe) (fun _ => NNReal.zero_le_coe)
    have hf : Measurable (fun z : X × Y => (f z.1 : ℝ)) :=
      (NNReal.continuous_coe.comp f.continuous).measurable.comp measurable_fst
    have hg : Measurable (fun z : X × Y => (g z.2 : ℝ)) :=
      (NNReal.continuous_coe.comp g.continuous).measurable.comp measurable_snd
    have hfg : Measurable (fun z : X × Y => F z.1 * G z.2) := hf.mul hg
    have hNonneg (z : X × Y) : 0 ≤ F z.1 * G z.2 := mul_nonneg NNReal.zero_le_coe NNReal.zero_le_coe
    have hLe (z : X × Y) :
        (f z.1 : ℝ≥0∞) * (g z.2 : ℝ≥0∞) ≤
          (nndist f 0 : ℝ≥0∞) * (nndist g 0 : ℝ≥0∞) :=
      mul_le_mul' (ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f _))
        (ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound g _))
    have hfin (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
        (∫⁻ z, (f z.1 : ℝ≥0∞) * (g z.2 : ℝ≥0∞) ∂ρ) ≠ ∞ := by
      apply ne_of_lt
      refine lt_of_le_of_lt (lintegral_mono hLe) ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) (measure_lt_top _ _)
    apply (ENNReal.toReal_eq_toReal_iff' (hfin μ) (hfin ν)).mp
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNonneg) hfg.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNonneg) hfg.aestronglyMeasurable] at hEq
    change (∫⁻ z : X × Y, ENNReal.ofReal ((f z.1 : ℝ) * (g z.2 : ℝ)) ∂μ).toReal =
      (∫⁻ z : X × Y, ENNReal.ofReal ((f z.1 : ℝ) * (g z.2 : ℝ)) ∂ν).toReal at hEq
    simpa only [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal] using hEq
  let Q (ρ : Measure (X × Y)) (g : Y →ᵇ ℝ≥0) :=
    (ρ.withDensity (fun z => (g z.2 : ℝ≥0∞))).map Prod.fst
  have hgM (g : Y →ᵇ ℝ≥0) : Measurable (fun z : X × Y => (g z.2 : ℝ≥0∞)) :=
    g.continuous.measurable.coe_nnreal_ennreal.comp measurable_snd
  haveI Q_finite (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (g : Y →ᵇ ℝ≥0) :
      IsFiniteMeasure (Q ρ g) := by
    constructor
    unfold Q
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (nndist g 0 : ℝ≥0∞)) (fun z => ?_)) ?_
    · exact ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound g z.2)
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hQ (g : Y →ᵇ ℝ≥0) : Q μ g = Q ν g := by
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    have hf := f.continuous.measurable.coe_nnreal_ennreal
    unfold Q
    rw [lintegral_map hf measurable_fst, lintegral_map hf measurable_fst]
    have hfM : Measurable (fun z : X × Y => (f z.1 : ℝ≥0∞)) := hf.comp measurable_fst
    rw [lintegral_withDensity_eq_lintegral_mul _ (hgM g) hfM,
      lintegral_withDensity_eq_lintegral_mul _ (hgM g) hfM]
    simpa only [Pi.mul_apply, mul_comm] using hTensor f g
  apply Measure.ext_prod
  intro s t hs ht
  let R (ρ : Measure (X × Y)) := (ρ.restrict (Prod.fst ⁻¹' s)).map Prod.snd
  have hR : R μ = R ν := by
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro g
    have hg := g.continuous.measurable.coe_nnreal_ennreal
    have he := congrArg (fun ρ : Measure X => ρ s) (hQ g)
    simp only [Q] at he
    rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs,
      withDensity_apply _ (measurable_fst hs), withDensity_apply _ (measurable_fst hs)] at he
    unfold R
    rw [lintegral_map hg measurable_snd, lintegral_map hg measurable_snd]
    exact he
  have he := congrArg (fun ρ : Measure Y => ρ t) hR
  simp only [R] at he
  rwa [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht,
    Measure.restrict_apply (measurable_snd ht), Measure.restrict_apply (measurable_snd ht),
    show Prod.snd ⁻¹' t ∩ Prod.fst ⁻¹' s = s ×ˢ t by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_prod]
      exact and_comm] at he

end

end SixVertexJams
