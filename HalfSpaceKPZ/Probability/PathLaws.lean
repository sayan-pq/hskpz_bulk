module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Determination of continuous-path laws by finite-dimensional laws -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ

/-- Two finite Borel measures on continuous real-valued paths agree if their
finite-dimensional distributions agree. This uses the topology of local uniform
convergence for the endpoint domains of the SHE. -/
theorem measure_eq_of_map_finset_eval_eq {D : Type*} [TopologicalSpace D]
    [SecondCountableTopology D] [LocallyCompactSpace D] (μ ν : Measure C(D, ℝ))
    [IsFiniteMeasure μ]
    (h : ∀ s : Finset D, μ.map (fun f : C(D, ℝ) ↦ s.restrict (⇑f)) =
      ν.map (fun f : C(D, ℝ) ↦ s.restrict (⇑f))) : μ = ν := by
  let e : C(D, ℝ) → D → ℝ := fun f ↦ f
  have he : Measurable e := Measurable.of_eval ContinuousMap.measurable_eval
  let P (s : Finset D) : Measure (s → ℝ) := μ.map (s.restrict ∘ e)
  have (s : Finset D) : IsFiniteMeasure (P s) := μ.isFiniteMeasure_map _
  have hμ : IsProjectiveLimit (μ.map e) P := by
    intro s
    rw [Measure.map_map s.measurable_restrict he]
  have hν : IsProjectiveLimit (ν.map e) P := by
    intro s
    rw [Measure.map_map s.measurable_restrict he]
    exact (h s).symm
  have hlaw := hμ.unique hν
  have hcomap : MeasurableSpace.comap e (inferInstance : MeasurableSpace (D → ℝ)) =
      (inferInstance : MeasurableSpace C(D, ℝ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    change MeasurableSpace.comap e (⨆ d : D, MeasurableSpace.comap (fun f : D → ℝ ↦ f d) inferInstance) = _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap e (inferInstance : MeasurableSpace (D → ℝ))] S := by
    rw [hcomap]
    exact hS
  obtain ⟨T, hT, rfl⟩ := (MeasurableSpace.measurableSet_comap (f := e)).mp
    hS'
  rw [← Measure.map_apply he hT, hlaw, Measure.map_apply he hT]

/-- Tightness and convergence of all finite-dimensional marginals imply weak
convergence on the continuous-path space. -/
theorem tendsto_pathLaw_of_isTightMeasureSet_of_map_finset_tendsto
    {D ι : Type*} [TopologicalSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    {l : Filter ι} {μ : ι → ProbabilityMeasure C(D, ℝ)} {ν : ProbabilityMeasure C(D, ℝ)}
    (hT : IsTightMeasureSet (range fun i ↦ (μ i : Measure C(D, ℝ))))
    (h : ∀ s : Finset D, Tendsto (fun i ↦ (μ i).map (fun f : C(D, ℝ) ↦ s.restrict (⇑f))) l
      (𝓝 (ν.map (fun f : C(D, ℝ) ↦ s.restrict (⇑f))))) : Tendsto μ l (𝓝 ν) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have hs : {p : Measure C(D, ℝ) | ∃ q ∈ range μ, (q : Measure C(D, ℝ)) = p} =
        range (fun i ↦ (μ i : Measure C(D, ℝ))) := by
      ext p
      constructor
      · rintro ⟨q, ⟨i, rfl⟩, hp⟩
        exact ⟨i, hp⟩
      · rintro ⟨i, rfl⟩
        exact ⟨μ i, mem_range_self i, rfl⟩
    rw [hs]
    exact hT
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  have hmem : Filter.map μ (U : Filter ι) ≤ 𝓟 (range μ) :=
    le_principal_iff.mpr (mem_map.2 (Eventually.of_forall fun i ↦ mem_range_self i))
  obtain ⟨ν', -, hν' : Tendsto μ _ _⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (hmem.trans (monotone_principal subset_closure))
  have hEq : ν' = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    apply measure_eq_of_map_finset_eval_eq
    intro s
    let e (f : C(D, ℝ)) (x : s) := f x
    have he : Continuous e := continuous_pi fun x ↦ continuous_eval_const (x : D)
    have hpush := tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν' hν' he) ((h s).comp hU)
    exact congrArg (fun p : ProbabilityMeasure (s → ℝ) ↦ (p : Measure (s → ℝ))) hpush
  exact hEq ▸ hν'

end HalfSpaceKPZ
