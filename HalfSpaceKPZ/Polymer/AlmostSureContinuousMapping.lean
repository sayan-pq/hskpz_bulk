module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Continuous mapping at almost every limit value -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Weak convergence is preserved by a measurable map that is continuous at
almost every value of the limiting random variable. -/
theorem tendstoInDistribution_comp_of_ae_continuousAt {Ω Ω' E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace F] [TopologicalSpace F] [OpensMeasurableSpace F]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z μ ν)
    {g : E → F} (hg : Measurable g) (hc : ∀ᵐ ω ∂ν, ContinuousAt g (Z ω)) :
    TendstoInDistribution (fun N ↦ g ∘ X N) atTop (g ∘ Z) μ ν := by
  refine ⟨fun N ↦ hg.comp_aemeasurable (h.forall_aemeasurable N),
    hg.comp_aemeasurable h.aemeasurable_limit, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  let A := g ⁻¹' C
  have hA : MeasurableSet A := hg hC.measurableSet
  change (limsup (fun N ↦ ((μ N).map (g ∘ X N)) C) atTop) ≤ (ν.map (g ∘ Z)) C
  have hpre (N : ℕ) : ((μ N).map (g ∘ X N)) C = ((μ N).map (X N)) A := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (h.forall_aemeasurable N),
      Measure.map_apply hg hC.measurableSet]
  have hZ : (ν.map (g ∘ Z)) C = (ν.map Z) A := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h.aemeasurable_limit,
      Measure.map_apply hg hC.measurableSet]
  have hlimit : (ν.map Z) (closure A) ≤ (ν.map Z) A := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit isClosed_closure.measurableSet,
      Measure.map_apply_of_aemeasurable h.aemeasurable_limit hA]
    apply measure_mono_ae
    filter_upwards [hc] with ω hω hmem
    have hn : NeBot (𝓝[A] Z ω) := mem_closure_iff_nhdsWithin_neBot.mp hmem
    have hl : Tendsto g (𝓝[A] Z ω) (𝓝 (g (Z ω))) := hω.tendsto.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ u in 𝓝[A] Z ω, g u ∈ C := self_mem_nhdsWithin
    exact hC.mem_of_tendsto hl he
  simp_rw [hpre,hZ]
  calc
    _ ≤ limsup (fun N ↦ ((μ N).map (X N)) (closure A)) atTop :=
      limsup_le_limsup (Eventually.of_forall fun N ↦ measure_mono subset_closure)
    _ ≤ (ν.map Z) (closure A) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto isClosed_closure
    _ ≤ _ := hlimit

end HalfSpaceKPZ.Polymer
