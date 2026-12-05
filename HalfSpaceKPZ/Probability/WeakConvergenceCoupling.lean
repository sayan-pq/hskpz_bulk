module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Weak convergence from close couplings -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ

/-- If one marginal of a coupling is fixed and the coordinates become
close in probability, the other marginal converges weakly to the fixed one. -/
theorem tendsto_probabilityMeasure_of_close_couplings
    {I E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {l : Filter I}
    {μ : ProbabilityMeasure E} {ν : I → ProbabilityMeasure E} {ρ : I → Measure (E × E)}
    (hFirst : ∀ i, (ρ i).fst = μ) (hSecond : ∀ i, (ρ i).snd = ν i)
    (hClose : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ ρ i {p | ε ≤ dist p.1 p.2}) l (𝓝 0)) :
    Tendsto ν l (𝓝 μ) := by
  let P (i : I) := LevyProkhorov.ofMeasure (ν i)
  let Q := LevyProkhorov.ofMeasure μ
  have hPQ : Tendsto P l (𝓝 Q) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(hClose (ε/2) (half_pos hε)).eventually_lt_const
      (ENNReal.ofReal_pos.mpr (half_pos hε))] with i hi
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    refine levyProkhorovDist_le_of_forall_le _ _ (half_pos hε).le fun δ S hδ mS ↦ ?_
    change (ν i : Measure E) S ≤ (μ : Measure E) (Metric.thickening δ S)+ENNReal.ofReal δ
    rw [← hFirst i,← hSecond i,Measure.fst,Measure.snd,Measure.map_apply measurable_fst
      Metric.isOpen_thickening.measurableSet,Measure.map_apply measurable_snd mS]
    have hsub : Prod.snd ⁻¹' S ⊆ (Prod.fst ⁻¹' Metric.thickening δ S) ∪
        {p : E × E | ε/2 ≤ dist p.1 p.2} := by
      intro p hp
      by_cases h : ε/2 ≤ dist p.1 p.2
      · exact Or.inr h
      · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨p.2,hp,(lt_of_not_ge h).trans hδ⟩)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (hi.le.trans (ENNReal.ofReal_le_ofReal hδ.le))))
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hPQ

end HalfSpaceKPZ
