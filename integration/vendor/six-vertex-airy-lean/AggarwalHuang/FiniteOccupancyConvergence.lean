import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Finite occupancy laws from avoidance probabilities

The probability that the occupied set is contained in a prescribed
subset determines each atom by downward inclusion. This also gives
convergence of every test of the finite occupied set.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

private theorem measurableSet_occupation_fiber {Ω J : Type*} [MeasurableSpace Ω]
    (f : Ω → Finset J) (hm : ∀ S, MeasurableSet {x | f x ⊆ S}) (S : Finset J) :
    MeasurableSet (f ⁻¹' {S}) := by
  classical
  have hE : f ⁻¹' {S} = {x | f x ⊆ S} \ ⋃ R ∈ S.powerset.erase S, {x | f x ⊆ R} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_diff,Set.mem_setOf_eq,
      Set.mem_iUnion,not_exists,Finset.mem_erase,Finset.mem_powerset]
    constructor
    · intro hx
      refine ⟨hx ▸ Finset.Subset.rfl,?_⟩
      intro R hR hsub
      apply hR.1
      exact Finset.Subset.antisymm hR.2 (hx ▸ hsub)
    · rintro ⟨hx,h⟩
      by_contra hne
      exact h (f x) ⟨hne,hx⟩ Finset.Subset.rfl
  rw [hE]
  exact (hm S).diff ((S.powerset.erase S).measurableSet_biUnion fun R _ => hm R)

private theorem measure_occupation_fiber_eq_lower_sub {Ω J : Type*} [MeasurableSpace Ω] [DecidableEq J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Finset J)
    (hm : ∀ S, MeasurableSet {x | f x ⊆ S}) (S : Finset J) :
    μ.real (f ⁻¹' {S}) =
      μ.real {x | f x ⊆ S} - ∑ R ∈ S.powerset.erase S, μ.real (f ⁻¹' {R}) := by
  classical
  have h := sum_measureReal_preimage_singleton (μ := μ) S.powerset (f := f)
    (fun R _ => measurableSet_occupation_fiber f hm R)
  have hE : f ⁻¹' (S.powerset : Set (Finset J)) = {x | f x ⊆ S} := by
    ext x
    simp
  rw [hE] at h
  have hs : S ∈ S.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  rw [← Finset.sum_erase_add _ (fun R => μ.real (f ⁻¹' {R})) hs] at h
  linarith only [h]

/-- If the probabilities for occupation of only a prescribed subset
converge, the probabilities for every predicate on occupied sites converge. -/
theorem tendsto_finiteOccupation_test_of_lowerEvents {Ω : ℕ → Type*} {Ω' J : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω'] [Fintype J]
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Ω') [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (f : ∀ n, Ω n → Finset J) (g : Ω' → Finset J)
    (hm : ∀ n S, MeasurableSet {x | f n x ⊆ S}) (hg : ∀ S, MeasurableSet {x | g x ⊆ S})
    (h : ∀ S, Tendsto (fun n => (μ n).real {x | f n x ⊆ S}) atTop
      (𝓝 (ν.real {x | g x ⊆ S}))) (P : Finset J → Prop) :
    Tendsto (fun n => (μ n).real {x | P (f n x)}) atTop (𝓝 (ν.real {x | P (g x)})) := by
  classical
  have hAtom (S : Finset J) :
      Tendsto (fun n => (μ n).real (f n ⁻¹' {S})) atTop (𝓝 (ν.real (g ⁻¹' {S}))) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      simp_rw [measure_occupation_fiber_eq_lower_sub _ _ (hm _) S]
      rw [measure_occupation_fiber_eq_lower_sub _ _ hg S]
      apply (h S).sub
      apply tendsto_finsetSum
      intro R hR
      have hr := Finset.mem_erase.mp hR
      exact ih R (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hr.2,hr.1⟩)
  let A := Finset.univ.filter P
  have hf (n : ℕ) :
      (μ n).real {x | P (f n x)} = ∑ S ∈ A, (μ n).real (f n ⁻¹' {S}) := by
    rw [sum_measureReal_preimage_singleton A
      (fun S _ => measurableSet_occupation_fiber (f n) (hm n) S)]
    congr 1
    ext x
    simp [A]
  have hG : ν.real {x | P (g x)} = ∑ S ∈ A, ν.real (g ⁻¹' {S}) := by
    rw [sum_measureReal_preimage_singleton A
      (fun S _ => measurableSet_occupation_fiber g hg S)]
    congr 1
    ext x
    simp [A]
  simp_rw [hf,hG]
  exact tendsto_finsetSum _ fun S _ => hAtom S

end

end AggarwalHuang
