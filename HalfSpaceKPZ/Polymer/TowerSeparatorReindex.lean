module

public import HalfSpaceKPZ.Polymer.TowerSeparatorExterior

/-! # Changing the coordinates of a conditional separator -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

theorem towerCompProd_map_separator {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Z) [IsMarkovKernel κ]
    (f : X → Y) (g : Y → X) (mf : Measurable f) (mg : Measurable g)
    (h : Function.LeftInverse g f) :
    (μ.compProd κ).map (Prod.map f id) = (μ.map f).compProd (κ.comap g mg) := by
  apply Measure.ext_of_lintegral
  intro a ma
  have mF : Measurable (Prod.map f (id : Z → Z)) := mf.prodMap measurable_id
  rw [lintegral_map ma mF]
  change (∫⁻ x, (a ∘ Prod.map f id) x ∂(μ.compProd κ)) = _
  rw [Measure.lintegral_compProd (ma.comp mF),Measure.lintegral_compProd ma]
  have mG : Measurable (fun y ↦ ∫⁻ z, a (y,z) ∂((κ.comap g mg) y)) :=
    Measurable.lintegral_kernel_prod_right (f := fun y z ↦ a (y,z)) ma
  rw [lintegral_map mG mf]
  apply lintegral_congr
  intro x
  rw [Kernel.comap_apply, h x]
  rfl

end HalfSpaceKPZ.Polymer
