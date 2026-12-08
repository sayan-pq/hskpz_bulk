import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite fibers and disjoint charts of proper local homeomorphisms

Properness gives compact fibers.  Local injectivity makes those fibers
discrete, hence finite.  Hausdorff separation in the source then shrinks
the actual local charts to pairwise disjoint source neighborhoods.
-/

namespace AggarwalHuang

open Set

noncomputable section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

theorem discreteTopology_fiber_of_localHomeomorph (hf : IsLocalHomeomorph f) (y : X) :
    DiscreteTopology (f ⁻¹' {y}) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro z
  obtain ⟨e,hz,he⟩ := hf z.val
  have hEq : (Subtype.val : (f ⁻¹' {y}) → E) ⁻¹' e.source={z} := by
    ext w
    constructor
    · intro hw
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      apply e.injOn hw hz
      rw [←he]
      exact w.property.trans z.property.symm
    · rintro rfl
      exact hz
  rw [←hEq]
  exact e.open_source.preimage continuous_subtype_val

theorem isCompact_fiber_of_properMap (hp : IsProperMap f) (y : X) :
    IsCompact (f ⁻¹' {y}) := hp.isCompact_preimage isCompact_singleton

theorem finite_fiber_of_proper_localHomeomorph
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f) (y : X) :
    (f ⁻¹' {y}).Finite :=
  (isCompact_fiber_of_properMap hp y).finite (isDiscrete_iff_discreteTopology.mpr (discreteTopology_fiber_of_localHomeomorph hf y))

theorem finite_fiber_type_of_proper_localHomeomorph
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f) (y : X) :
    Finite (f ⁻¹' {y}) := (finite_fiber_of_proper_localHomeomorph hf hp y).to_subtype

/-- Every point of an actual fiber admits a genuine local chart with
pairwise disjoint sources.  Restriction keeps the global chart function
identical to the given local homeomorphism. -/
theorem exists_disjoint_fiber_charts_of_proper_localHomeomorph [T2Space E]
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f) (y : X) :
    ∃ e : (f ⁻¹' {y}) → OpenPartialHomeomorph E X,
      (∀ z,z.val ∈ (e z).source) ∧
      (∀ z,(e z : E → X)=f) ∧
      (∀ z,y ∈ (e z).target) ∧
      Pairwise (fun z w => Disjoint (e z).source (e w).source) := by
  classical
  obtain ⟨U,hU,hDisj⟩ := (finite_fiber_of_proper_localHomeomorph hf hp y).t2_separation
  choose e he heq using (fun z : (f ⁻¹' {y}) => hf z.val)
  let c : (f ⁻¹' {y}) → OpenPartialHomeomorph E X :=
    fun z => (e z).restrOpen (U z.val) (hU z.val).2
  have hcSource (z : (f ⁻¹' {y})) : z.val ∈ (c z).source :=
    ⟨he z,(hU z.val).1⟩
  have hcEq (z : (f ⁻¹' {y})) : (c z : E → X)=f := by
    change (e z : E → X)=f
    exact (heq z).symm
  refine ⟨c,hcSource,hcEq,?_,?_⟩
  · intro z
    have h := (c z).map_source (hcSource z)
    rw [hcEq z,z.property] at h
    exact h
  · intro z w hzw
    have hVal : z.val ≠ w.val := fun h => hzw (Subtype.ext h)
    exact (hDisj z.property w.property hVal).mono (fun _ h => h.2) (fun _ h => h.2)

end
end AggarwalHuang
