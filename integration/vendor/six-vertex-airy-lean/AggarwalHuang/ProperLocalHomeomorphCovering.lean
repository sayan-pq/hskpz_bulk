import AggarwalHuang.FiniteSheetCovering
import AggarwalHuang.ProperLocalHomeomorphFibers

/-!
# A proper local homeomorphism on a Hausdorff domain is a covering map

Compact discrete fibers are finite. Hausdorff separation provides
pairwise disjoint inverse charts, and closedness removes additional
sheets over a common neighborhood. Empty fibers are included in the
same construction.
-/

namespace AggarwalHuang

open Set Topology

noncomputable section

theorem isCoveringMap_of_proper_localHomeomorph
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    {f : E → X} (hf : IsLocalHomeomorph f) (hp : IsProperMap f) :
    IsCoveringMap f := by
  intro y
  haveI : Finite (f ⁻¹' {y}) := finite_fiber_of_proper_localHomeomorph hf hp y
  haveI : DiscreteTopology (f ⁻¹' {y}) := discreteTopology_fiber_of_localHomeomorph hf y
  obtain ⟨e,hSource,hFun,hTarget,hDisjoint⟩ :=
    exists_disjoint_fiber_charts_of_proper_localHomeomorph hf hp y
  apply isEvenlyCovered_of_finite_disjoint_charts hp.continuous hp.isClosedMap y e
    (fun i z _ => congrFun (hFun i) z) hTarget _ hDisjoint
  intro z hz
  exact mem_iUnion.mpr ⟨⟨z,hz⟩,hSource ⟨z,hz⟩⟩

end
end AggarwalHuang
