module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Determining laws on a product by separated tests -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace HalfSpaceKPZ

private noncomputable def secondWeightedFirstLaw
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (P : Measure (X × Y)) [IsFiniteMeasure P] (g : Y →ᵇ ℝ≥0) : FiniteMeasure X := by
  let W : Measure (X × Y) := P.withDensity (fun p ↦ ↑(g p.2))
  let q : (X × Y) →ᵇ ℝ≥0 := g.compContinuous ⟨Prod.snd,continuous_snd⟩
  let _ : IsFiniteMeasure W := isFiniteMeasure_withDensity
    (q.lintegral_lt_top_of_nnreal P).ne
  exact ⟨W.map Prod.fst,inferInstance⟩

/-- Nonnegative bounded continuous tests that factor over the two
coordinates determine a finite Borel law on the product. -/
theorem measure_eq_of_lintegral_productTests
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {P Q : Measure (X × Y)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (f : X →ᵇ ℝ≥0) (g : Y →ᵇ ℝ≥0),
      (∫⁻ p, (f p.1 : ℝ≥0∞)*(g p.2 : ℝ≥0∞) ∂P) = ∫⁻ p, (f p.1 : ℝ≥0∞)*(g p.2 : ℝ≥0∞) ∂Q) :
    P = Q := by
  have hWeighted (g : Y →ᵇ ℝ≥0) : secondWeightedFirstLaw P g = secondWeightedFirstLaw Q g := by
    apply FiniteMeasure.ext_of_forall_lintegral_eq
    intro f
    have hInt (V : Measure (X × Y)) [IsFiniteMeasure V] :
        (∫⁻ x, ↑(f x) ∂(secondWeightedFirstLaw V g).toMeasure) =
          ∫⁻ p, (f p.1 : ℝ≥0∞)*(g p.2 : ℝ≥0∞) ∂V := by
      let k (p : X × Y) := (g p.2 : ℝ≥0∞)
      let l (p : X × Y) := (f p.1 : ℝ≥0∞)
      have mk : Measurable k := (g.measurable.comp measurable_snd).coe_nnreal_ennreal
      have ml : Measurable l := (f.measurable.comp measurable_fst).coe_nnreal_ennreal
      have mf : Measurable (fun x : X ↦ (f x : ℝ≥0∞)) := f.measurable.coe_nnreal_ennreal
      unfold secondWeightedFirstLaw
      change (∫⁻ x, ↑(f x) ∂(V.withDensity k).map Prod.fst) = _
      rw [lintegral_map mf measurable_fst,
        lintegral_withDensity_eq_lintegral_mul V mk ml]
      exact lintegral_congr fun p ↦ show (g p.2:ℝ≥0∞)*(f p.1:ℝ≥0∞) = _ from mul_comm _ _
    rw [hInt P,hInt Q,h f g]
  apply Measure.ext_prod
  intro A B mA mB
  let P₀ : FiniteMeasure Y := ⟨(P.restrict (Prod.fst ⁻¹' A)).map Prod.snd,inferInstance⟩
  let Q₀ : FiniteMeasure Y := ⟨(Q.restrict (Prod.fst ⁻¹' A)).map Prod.snd,inferInstance⟩
  have hSecond : P₀ = Q₀ := by
    apply FiniteMeasure.ext_of_forall_lintegral_eq
    intro g
    have hApply (V : Measure (X × Y)) [IsFiniteMeasure V] :
        (secondWeightedFirstLaw V g).toMeasure A =
          ∫⁻ y, ↑(g y) ∂(V.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
      unfold secondWeightedFirstLaw
      have mg : Measurable (fun y : Y ↦ (g y : ℝ≥0∞)) := g.measurable.coe_nnreal_ennreal
      change ((V.withDensity fun p ↦ ↑(g p.2)).map Prod.fst) A = _
      rw [Measure.map_apply measurable_fst mA,withDensity_apply _ (measurable_fst mA),
        lintegral_map mg measurable_snd]
    change (∫⁻ y, ↑(g y) ∂(P.restrict (Prod.fst ⁻¹' A)).map Prod.snd) =
      ∫⁻ y, ↑(g y) ∂(Q.restrict (Prod.fst ⁻¹' A)).map Prod.snd
    rw [← hApply P,← hApply Q,hWeighted g]
  have hSecond' := congrArg (fun V : FiniteMeasure Y ↦ V.toMeasure B) hSecond
  change ((P.restrict (Prod.fst ⁻¹' A)).map Prod.snd) B = ((Q.restrict (Prod.fst ⁻¹' A)).map Prod.snd) B at hSecond'
  simpa only [Measure.map_apply measurable_snd mB,Measure.restrict_apply (measurable_snd mB),
    Set.inter_comm (Prod.snd ⁻¹' B),← Set.prod_eq] using hSecond'

end HalfSpaceKPZ
