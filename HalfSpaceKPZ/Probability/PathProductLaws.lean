module

public import HalfSpaceKPZ.Probability.PathLaws
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Finite-dimensional determination of joint laws of continuous paths -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ

/-- Finite-dimensional laws determine a measure whenever the coordinate
maps generate the measurable structure. -/
theorem measure_eq_of_map_finset_of_eval_generates {Ω I : Type*} [MeasurableSpace Ω]
    (E : Ω → I → ℝ) (mE : Measurable E)
    (hGen : MeasurableSpace.comap E inferInstance = (inferInstance : MeasurableSpace Ω))
    {μ ν : Measure Ω} [IsFiniteMeasure μ]
    (h : ∀ S : Finset I, μ.map (S.restrict ∘ E) = ν.map (S.restrict ∘ E)) : μ = ν := by
  let P (S : Finset I) := μ.map (S.restrict ∘ E)
  have (S : Finset I) : IsFiniteMeasure (P S) := μ.isFiniteMeasure_map _
  have hμ : IsProjectiveLimit (μ.map E) P := fun S ↦ Measure.map_map S.measurable_restrict mE
  have hν : IsProjectiveLimit (ν.map E) P := by
    intro S
    rw [Measure.map_map S.measurable_restrict mE]
    exact (h S).symm
  have hLaw := hμ.unique hν
  ext U mU
  have mU' : MeasurableSet[MeasurableSpace.comap E inferInstance] U := hGen.symm ▸ mU
  obtain ⟨V,mV,rfl⟩ := (MeasurableSpace.measurableSet_comap (f := E)).mp mU'
  rw [← Measure.map_apply mE mV,hLaw,Measure.map_apply mE mV]

/-- Evaluate the path of the selected index at its own time coordinate. -/
@[expose] def pathProductEvaluation {I : Type*} {D : I → Type*} [∀ i, TopologicalSpace (D i)]
    (f : ∀ i, C(D i,ℝ)) (x : Σ i, D i) : ℝ := f x.1 x.2

theorem measurable_pathProductEvaluation {I : Type*} {D : I → Type*} [∀ i, TopologicalSpace (D i)]
    [∀ i, SecondCountableTopology (D i)] [∀ i, LocallyCompactSpace (D i)] :
    Measurable (pathProductEvaluation (D := D)) :=
  Measurable.of_eval fun p ↦ (ContinuousMap.measurable_eval p.2).comp (measurable_pi_apply p.1)

/-- Finite joint samples identify a product law on continuous paths even
when the paths have different time domains and have arbitrary dependence. -/
theorem measure_eq_of_map_finset_pathProductEvaluation_eq {I : Type*} {D : I → Type*}
    [∀ i, TopologicalSpace (D i)] [∀ i, SecondCountableTopology (D i)] [∀ i, LocallyCompactSpace (D i)]
    {μ ν : Measure (∀ i, C(D i,ℝ))} [IsFiniteMeasure μ]
    (h : ∀ S : Finset (Σ i,D i), μ.map (S.restrict ∘ pathProductEvaluation) =
      ν.map (S.restrict ∘ pathProductEvaluation)) : μ = ν := by
  apply measure_eq_of_map_finset_of_eval_generates pathProductEvaluation measurable_pathProductEvaluation _ h
  rw [show (inferInstance : MeasurableSpace (∀ i, C(D i,ℝ))) =
      ⨆ i, MeasurableSpace.comap (fun f : ∀ i, C(D i,ℝ) ↦ f i) inferInstance from rfl]
  rw [show pathProductEvaluation (D := D) = fun f x ↦ f x.1 x.2 from rfl,
    MeasurableSpace.comap_process_pi]
  simp_rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
  exact iSup_sigma (f := fun x : Σ i,D i ↦
    MeasurableSpace.comap (fun f : ∀ i, C(D i,ℝ) ↦ f x.1 x.2) inferInstance)

/-- Tightness and convergence of all tagged finite evaluations identify
weak convergence of a finite family of continuous fields. -/
theorem tendsto_pathProductLaw_of_isTightMeasureSet_of_map_finset_tendsto
    {I ι : Type*} [Fintype I] {D : I → Type*}
    [∀ i, TopologicalSpace (D i)] [∀ i, SecondCountableTopology (D i)]
    [∀ i, LocallyCompactSpace (D i)]
    {l : Filter ι} {μ : ι → ProbabilityMeasure (∀ i, C(D i, ℝ))}
    {ν : ProbabilityMeasure (∀ i, C(D i, ℝ))}
    (hT : IsTightMeasureSet (range fun i ↦ (μ i : Measure (∀ j, C(D j,ℝ)))))
    (h : ∀ s : Finset (Σ i, D i), Tendsto (fun i ↦ (μ i).map (s.restrict ∘ pathProductEvaluation)) l
      (𝓝 (ν.map (s.restrict ∘ pathProductEvaluation)))) : Tendsto μ l (𝓝 ν) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hT using 1
    ext p
    constructor
    · rintro ⟨q,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨μ i,mem_range_self i,rfl⟩
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  have hmem : Filter.map μ (U : Filter ι) ≤ 𝓟 (range μ) :=
    le_principal_iff.mpr (mem_map.2 (Eventually.of_forall fun i ↦ mem_range_self i))
  obtain ⟨ν', -, hν' : Tendsto μ _ _⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (hmem.trans (monotone_principal subset_closure))
  have hEq : ν' = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    apply measure_eq_of_map_finset_pathProductEvaluation_eq
    intro s
    have he : Continuous (s.restrict ∘ pathProductEvaluation) :=
      continuous_pi fun x ↦ (continuous_eval_const x.val.2).comp (continuous_apply x.val.1)
    have hpush := tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν' hν' he) ((h s).comp hU)
    exact congrArg (fun p : ProbabilityMeasure (s → ℝ) ↦ (p : Measure (s → ℝ))) hpush
  exact hEq ▸ hν'

private def pathPairEvaluation {D E : Type*} [TopologicalSpace D] [TopologicalSpace E]
    (p : C(D,ℝ) × C(E,ℝ)) : D ⊕ E → ℝ := Sum.elim (⇑p.1) (⇑p.2)

private theorem measurable_pathPairEvaluation {D E : Type*} [TopologicalSpace D] [TopologicalSpace E]
    [SecondCountableTopology D] [LocallyCompactSpace D] [SecondCountableTopology E] [LocallyCompactSpace E] :
    Measurable (pathPairEvaluation (D := D) (E := E)) := by
  apply Measurable.of_eval
  intro q
  cases q with
  | inl d => exact (ContinuousMap.measurable_eval d).comp measurable_fst
  | inr e => exact (ContinuousMap.measurable_eval e).comp measurable_snd

/-- Finite grids that sample both sides of a path pair determine its joint law. -/
theorem measure_eq_of_map_finset_pathPairEvaluation_eq {D E : Type*}
    [TopologicalSpace D] [TopologicalSpace E] [SecondCountableTopology D] [LocallyCompactSpace D]
    [SecondCountableTopology E] [LocallyCompactSpace E]
    {μ ν : Measure (C(D,ℝ) × C(E,ℝ))} [IsFiniteMeasure μ]
    (h : ∀ (S : Finset D) (T : Finset E),
      μ.map (fun p : C(D,ℝ) × C(E,ℝ) ↦ (S.restrict (⇑p.1),T.restrict (⇑p.2))) =
        ν.map (fun p : C(D,ℝ) × C(E,ℝ) ↦ (S.restrict (⇑p.1),T.restrict (⇑p.2)))) : μ = ν := by
  classical
  apply measure_eq_of_map_finset_of_eval_generates pathPairEvaluation measurable_pathPairEvaluation
  · rw [show pathPairEvaluation (D := D) (E := E) =
        fun (p : C(D,ℝ) × C(E,ℝ)) q ↦ Sum.elim (⇑p.1) (⇑p.2) q from rfl,
      MeasurableSpace.comap_process_pi,iSup_sum]
    change _ = MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd inferInstance
    simp_rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    rfl
  · intro U
    let S : Finset D := U.biUnion (fun q ↦ q.elim (fun d ↦ {d}) fun _ ↦ ∅)
    let T : Finset E := U.biUnion (fun q ↦ q.elim (fun _ ↦ ∅) fun e ↦ {e})
    have hS (d : D) (hd : Sum.inl d ∈ U) : d ∈ S :=
      Finset.mem_biUnion.mpr ⟨Sum.inl d,hd,Finset.mem_singleton_self _⟩
    have hT (e : E) (he : Sum.inr e ∈ U) : e ∈ T :=
      Finset.mem_biUnion.mpr ⟨Sum.inr e,he,Finset.mem_singleton_self _⟩
    let V (p : C(D,ℝ) × C(E,ℝ)) := (S.restrict (⇑p.1),T.restrict (⇑p.2))
    let F (x : (S → ℝ) × (T → ℝ)) (q : U) : ℝ :=
      match q with
      | ⟨Sum.inl d,hd⟩ => x.1 ⟨d,hS d hd⟩
      | ⟨Sum.inr e,he⟩ => x.2 ⟨e,hT e he⟩
    have mV : Measurable V := by
      exact (Measurable.of_eval (fun d : S ↦ (ContinuousMap.measurable_eval d.val).comp measurable_fst)).prodMk
        (Measurable.of_eval (fun e : T ↦ (ContinuousMap.measurable_eval e.val).comp measurable_snd))
    have mF : Measurable F := by
      apply Measurable.of_eval
      rintro ⟨d|e,h⟩
      · exact (measurable_pi_apply (⟨d,hS d h⟩ : S)).comp measurable_fst
      · exact (measurable_pi_apply (⟨e,hT e h⟩ : T)).comp measurable_snd
    have hV : U.restrict ∘ pathPairEvaluation = F ∘ V := by
      funext p q
      obtain ⟨d|e,h⟩ := q <;> rfl
    rw [hV,← Measure.map_map mF mV,← Measure.map_map mF mV]
    congr 1
    exact h S T

end HalfSpaceKPZ
