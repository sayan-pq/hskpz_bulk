module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Projection of observed histories and the next-state kernel -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- A history kernel pulled back along an observation map remains the
same kernel after projecting the recorded history. -/
theorem map_compProd_comap_history {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel Y Z) [IsSFiniteKernel K]
    (f : X → Y) (mf : Measurable f) :
    (μ.compProd (K.comap f mf)).map (Prod.map f (id : Z → Z)) =
      (μ.map f).compProd K := by
  let F := Prod.map f (id : Z → Z)
  have mF : Measurable F := mf.prodMap measurable_id
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply mF hs,Measure.compProd_apply (mF hs),Measure.compProd_apply hs]
  let G (y : Y) := K y (Prod.mk y ⁻¹' s)
  have mG : Measurable G := Kernel.measurable_kernel_prodMk_left hs
  rw [lintegral_map mG mf]
  apply lintegral_congr
  intro x
  rw [Kernel.comap_apply]
  rfl

/-- Project a weighted product onto its first coordinate by integrating
the density in the second coordinate. -/
theorem map_fst_withDensity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {g : X × Y → ℝ≥0∞} (mg : Measurable g) :
    ((μ.prod ν).withDensity g).map Prod.fst = μ.withDensity (fun x ↦ ∫⁻ y, g (x,y) ∂ν) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),withDensity_apply _ hs,
    ←lintegral_indicator (measurable_fst hs),←lintegral_indicator hs]
  rw [lintegral_prod _ (mg.indicator (measurable_fst hs)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    apply lintegral_congr
    intro y
    exact indicator_of_mem (show (x,y) ∈ Prod.fst ⁻¹' s from hx) g
  · rw [indicator_of_notMem hx]
    have h (y : Y) : (Prod.fst ⁻¹' s).indicator g (x,y) = 0 :=
      indicator_of_notMem (show (x,y) ∉ Prod.fst ⁻¹' s from hx) g
    simp only [h,lintegral_zero]

end HalfSpaceKPZ
