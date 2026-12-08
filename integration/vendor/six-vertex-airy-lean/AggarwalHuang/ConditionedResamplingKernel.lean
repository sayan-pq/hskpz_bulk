import AggarwalHuang.CouplingResamplingImprovement
import AggarwalHuang.SectionConditionPositive

/-!
# Invariant Markov resampling of a conditioned product
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Keep the first coordinate and resample the second from its genuine
conditional law. Zero-mass sections receive a fixed point mass. -/
def conditionedProductResamplingKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {W : Set (X × Y)} (hW : MeasurableSet W) (fallback : Y) :
    Kernel (X × Y) (X × Y) :=
  (Kernel.id ×ₖ sectionConditionKernel ν W hW fallback).comap Prod.fst measurable_fst

instance conditionedProductResamplingKernel_isMarkov {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {W : Set (X × Y)} (hW : MeasurableSet W) (fallback : Y) :
    IsMarkovKernel (conditionedProductResamplingKernel ν hW fallback) := by
  unfold conditionedProductResamplingKernel
  infer_instance

/-- Conditioned-product resampling preserves the whole conditioned law. -/
theorem conditionedProductResamplingKernel_invariant {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {W : Set (X × Y)} (hW : MeasurableSet W) (fallback : Y) :
    conditionedProductResamplingKernel ν hW fallback ∘ₘ ((μ.prod ν)[|W]) =
      (μ.prod ν)[|W] := by
  let Q := (μ.prod ν)[|W]
  haveI : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure ((μ.prod ν)[|W]))
  haveI : IsFiniteMeasure Q.fst := Measure.isFiniteMeasure_map _ _
  haveI : SFinite Q.fst := inferInstance
  rw [conditionedProductResamplingKernel,comap_comp_measure,← Measure.fst,
    ← Measure.compProd_eq_comp_prod]
  exact (cond_prod_eq_sectionConditionKernel hW fallback).symm

/-- Carry the resampling kernel through a measurable identification of
the full state with its exterior and interior coordinates. -/
def conditionedEquivResamplingKernel {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (e : Ω ≃ᵐ X × Y) (ν : Measure Y) [IsFiniteMeasure ν]
    {W : Set (X × Y)} (hW : MeasurableSet W) (fallback : Y) : Kernel Ω Ω :=
  ((conditionedProductResamplingKernel ν hW fallback).comap e e.measurable).map e.symm

instance conditionedEquivResamplingKernel_isMarkov {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (e : Ω ≃ᵐ X × Y) (ν : Measure Y) [IsFiniteMeasure ν]
    {W : Set (X × Y)} (hW : MeasurableSet W) (fallback : Y) :
    IsMarkovKernel (conditionedEquivResamplingKernel e ν hW fallback) := by
  unfold conditionedEquivResamplingKernel
  exact Kernel.IsMarkovKernel.map _ e.symm.measurable

/-- On a positive section the completed kernel is precisely the
conditioned interior law reattached to the fixed exterior. -/
theorem conditionedEquivResamplingKernel_apply {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (e : Ω ≃ᵐ X × Y) (ν : Measure Y) [IsFiniteMeasure ν]
    {W : Set (X × Y)} (hW : MeasurableSet W) (fallback : Y) (p : Ω)
    (hPos : ν (Prod.mk (e p).1 ⁻¹' W) ≠ 0) :
    conditionedEquivResamplingKernel e ν hW fallback p =
      (ν[|Prod.mk (e p).1 ⁻¹' W]).map (fun y => e.symm ((e p).1,y)) := by
  ext S hS
  rw [conditionedEquivResamplingKernel,Kernel.map_apply' _ e.symm.measurable _ hS,
    Kernel.comap_apply,conditionedProductResamplingKernel,Kernel.comap_apply,
    Kernel.id_prod_apply' _ _ (e.symm.measurable hS),
    sectionConditionKernel_apply_of_ne_zero ν fallback hPos]
  have hF : Measurable (fun y : Y => e.symm ((e p).1,y)) :=
    e.symm.measurable.comp measurable_prodMk_left
  rw [Measure.map_apply hF hS]
  rfl

theorem conditionedEquivResamplingKernel_invariant {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (e : Ω ≃ᵐ X × Y) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {W : Set (X × Y)} (hW : MeasurableSet W) (fallback : Y) :
    conditionedEquivResamplingKernel e ν hW fallback ∘ₘ (((μ.prod ν)[|W]).map e.symm) =
      ((μ.prod ν)[|W]).map e.symm := by
  rw [conditionedEquivResamplingKernel,← Measure.map_comp _ _ e.symm.measurable,
    comap_comp_measure,Measure.map_map e.measurable e.symm.measurable,
    show (e : Ω → X × Y) ∘ (e.symm : X × Y → Ω)=id from funext e.apply_symm_apply,
    Measure.map_id,conditionedProductResamplingKernel_invariant]

end
end AggarwalHuang
