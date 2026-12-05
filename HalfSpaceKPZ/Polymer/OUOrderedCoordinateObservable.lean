module

public import HalfSpaceKPZ.Polymer.OUConfigurationOrderedIncrement
public import HalfSpaceKPZ.Polymer.OUCoordinateObservable

/-! # Descending order statistics as OU coordinate observables -/

noncomputable section

public section

open Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Every descending order statistic is a coordinate observable for
the rank-uniform noncolliding OU argument. -/
@[expose] def ouOrderedObservable (n : ℕ) (i : Fin (n+1)) : OUCoordinateObservable n where
  observe := fun x ↦ orderedConfiguration x i
  measurable := (measurable_pi_apply i).comp measurable_orderedConfiguration
  permutation x σ := congrFun (orderedConfiguration_perm x σ) i
  isCoordinate x := ⟨Tuple.sortDesc x i,rfl⟩
  abs_sub_le _ _ D h := abs_orderedConfiguration_sub_le D h i
  tendsto_normalizedIncrement x z j hx hj := by
    have e : Tuple.sortDesc x i = j := hx hj
    simpa only [← e,ouNormalizedOrderedIncrement,ouNormalizedObservableIncrement] using tendsto_ouNormalizedOrderedIncrement i x z hx

@[simp] theorem ouOrderedObservable_observe (n : ℕ) (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    (ouOrderedObservable n i).observe x = orderedConfiguration x i := rfl

end HalfSpaceKPZ.Polymer
