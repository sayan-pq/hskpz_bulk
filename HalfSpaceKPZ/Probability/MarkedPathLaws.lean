module

public import HalfSpaceKPZ.Probability.PathLaws
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Determination of a continuous-path law with a terminal mark -/

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

/-- The joint finite-dimensional laws of evaluations and the retained mark
determine the entire marked continuous-path law. -/
theorem measure_eq_of_map_finset_eval_mark_eq {D Y : Type*} [TopologicalSpace D]
    [SecondCountableTopology D] [LocallyCompactSpace D] [MeasurableSpace Y]
    (μ ν : Measure (C(D,ℝ) × Y)) [IsFiniteMeasure μ]
    (h : ∀ s : Finset D,
      μ.map (fun q : C(D,ℝ) × Y ↦ (s.restrict (⇑q.1),q.2)) =
      ν.map (fun q : C(D,ℝ) × Y ↦ (s.restrict (⇑q.1),q.2))) :
    μ = ν := by
  apply Measure.ext_prod
  intro A B hA hB
  let μB := (μ.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  let νB := (ν.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  have hB' : MeasurableSet (Prod.snd ⁻¹' B : Set (C(D,ℝ) × Y)) :=
    measurable_snd hB
  have hμB : IsFiniteMeasure μB := inferInstance
  have hEval (s : Finset D) : Measurable (fun f : C(D,ℝ) ↦ s.restrict (⇑f)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval i.1
  have hF : μB = νB := by
    apply measure_eq_of_map_finset_eval_eq
    intro s
    let E (f : C(D,ℝ)) := s.restrict (⇑f)
    let P (q : C(D,ℝ) × Y) := (E q.1,q.2)
    have mE : Measurable E := hEval s
    have mP : Measurable P := (mE.comp measurable_fst).prodMk measurable_snd
    ext U hU
    have hApply (ξ : Measure (C(D,ℝ) × Y)) :
        (((ξ.restrict (Prod.snd ⁻¹' B)).map Prod.fst).map E) U =
          (ξ.map P) (U ×ˢ B) := by
      rw [Measure.map_map mE measurable_fst,
        Measure.map_apply (mE.comp measurable_fst) hU,
        Measure.restrict_apply ((mE.comp measurable_fst) hU),
        Measure.map_apply mP (hU.prod hB)]
      rfl
    rw [show μB = _ from rfl,show νB = _ from rfl,hApply μ,hApply ν,h s]
  have hApply (ξ : Measure (C(D,ℝ) × Y)) :
      ((ξ.restrict (Prod.snd ⁻¹' B)).map Prod.fst) A = ξ (A ×ˢ B) := by
    rw [Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA)]
    rfl
  rw [← hApply μ,← hApply ν]
  exact congrArg (fun (ξ : Measure C(D,ℝ)) ↦ ξ A) hF

end HalfSpaceKPZ
