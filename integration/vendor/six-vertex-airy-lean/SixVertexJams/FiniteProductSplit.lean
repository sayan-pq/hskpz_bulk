import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Reordering a finite family of independent pairs
-/

namespace SixVertexJams

open Set MeasureTheory
open scoped BigOperators

/-- The pair of coordinate projections of a finite product of independent pairs. -/
theorem map_pi_prod_split {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β] (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    (Measure.pi fun i => (μ i).prod (ν i)).map (fun z => ((fun i => (z i).1), fun i => (z i).2)) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  let F (z : ι → α × β) := ((fun i => (z i).1), fun i => (z i).2)
  have hF : Measurable F :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  let C : ι → Set (Set α) := fun _ => {s | MeasurableSet s}
  let D : ι → Set (Set β) := fun _ => {s | MeasurableSet s}
  let A := Set.pi Set.univ '' Set.pi Set.univ C
  let B := Set.pi Set.univ '' Set.pi Set.univ D
  have hA : MeasurableSpace.generateFrom A = (inferInstance : MeasurableSpace (ι → α)) :=
    generateFrom_eq_pi (fun _ => MeasurableSpace.generateFrom_measurableSet)
      (fun _ => isCountablySpanning_measurableSet)
  have hB : MeasurableSpace.generateFrom B = (inferInstance : MeasurableSpace (ι → β)) :=
    generateFrom_eq_pi (fun _ => MeasurableSpace.generateFrom_measurableSet)
      (fun _ => isCountablySpanning_measurableSet)
  have hsysA : IsPiSystem A := IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet
  have hsysB : IsPiSystem B := IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet
  have hspanA : (Measure.pi μ).FiniteSpanningSetsIn A :=
    Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn
  have hspanB : (Measure.pi ν).FiniteSpanningSetsIn B :=
    Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn
  symm
  apply Measure.prod_eq_generateFrom hA hB hsysA hsysB hspanA hspanB
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs' (i : ι) : MeasurableSet (s i) := hs i (by trivial)
  have ht' (i : ι) : MeasurableSet (t i) := ht i (by trivial)
  have he : F ⁻¹' ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) =
      Set.univ.pi (fun i => (s i) ×ˢ (t i)) := by
    ext z
    simp [F, forall_and]
  change (Measure.pi fun i => (μ i).prod (ν i)).map F _ = _
  rw [Measure.map_apply hF ((MeasurableSet.univ_pi hs').prod (MeasurableSet.univ_pi ht')),
    he, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Measure.prod_prod _ _

end SixVertexJams
