module

public import HalfSpaceKPZ.Probability.MarkedPathLaws
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Weak limits of two jointly observed continuous paths -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- Evaluation on arbitrary finite probe sets in both path coordinates
determines a joint continuous-path law. -/
theorem measure_eq_of_map_finset_eval_pair_eq
    {D E : Type*} [TopologicalSpace D] [TopologicalSpace E]
    [SecondCountableTopology D] [SecondCountableTopology E] [LocallyCompactSpace D] [LocallyCompactSpace E]
    (μ ν : Measure (C(D,ℝ) × C(E,ℝ))) [IsFiniteMeasure μ]
    (h : ∀ (s : Finset D) (t : Finset E),
      μ.map (fun q : C(D,ℝ) × C(E,ℝ) ↦ (s.restrict (⇑q.1),t.restrict (⇑q.2))) =
      ν.map (fun q : C(D,ℝ) × C(E,ℝ) ↦ (s.restrict (⇑q.1),t.restrict (⇑q.2)))) : μ = ν := by
  apply measure_eq_of_map_finset_eval_mark_eq
  intro s
  let F (q : C(D,ℝ) × C(E,ℝ)) := (s.restrict (⇑q.1),q.2)
  let σ : (s → ℝ) × C(E,ℝ) ≃ᵐ C(E,ℝ) × (s → ℝ) := MeasurableEquiv.prodComm
  have mA : Measurable (fun q : C(D,ℝ) ↦ s.restrict (⇑q)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval i.1
  have mF : Measurable F := (mA.comp measurable_fst).prodMk measurable_snd
  apply σ.measurableEmbedding.map_injective
  rw [Measure.map_map σ.measurable mF,Measure.map_map σ.measurable mF]
  apply measure_eq_of_map_finset_eval_mark_eq
  intro t
  let G (q : C(E,ℝ) × (s → ℝ)) := (t.restrict (⇑q.1),q.2)
  let H (q : C(D,ℝ) × C(E,ℝ)) := (s.restrict (⇑q.1),t.restrict (⇑q.2))
  have mB : Measurable (fun q : C(E,ℝ) ↦ t.restrict (⇑q)) :=
    Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval j.1
  have mG : Measurable G := (mB.comp measurable_fst).prodMk measurable_snd
  have mH : Measurable H := (mA.comp measurable_fst).prodMk (mB.comp measurable_snd)
  change ((μ.map (σ ∘ F)).map G) = ((ν.map (σ ∘ F)).map G)
  rw [Measure.map_map mG (σ.measurable.comp mF),Measure.map_map mG (σ.measurable.comp mF)]
  change μ.map (Prod.swap ∘ H) = ν.map (Prod.swap ∘ H)
  rw [← Measure.map_map measurable_swap mH,← Measure.map_map measurable_swap mH,h s t]

/-- A family of couplings with fixed tight marginals is tight on the
product space. -/
theorem isTightMeasureSet_pair_of_fixed_marginals
    {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μ : I → Measure (X × Y)}
    {ρ : Measure X} {κ : Measure Y}
    (hρ : IsTightMeasureSet {ρ}) (hκ : IsTightMeasureSet {κ})
    (hL : ∀ i, (μ i).map Prod.fst = ρ) (hR : ∀ i, (μ i).map Prod.snd = κ) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hρ hκ ⊢
  intro ε hε
  obtain ⟨K,hK,hKp⟩ := hρ (ε/2) (ENNReal.half_pos hε.ne')
  obtain ⟨L,hL',hLp⟩ := hκ (ε/2) (ENNReal.half_pos hε.ne')
  refine ⟨K ×ˢ L,hK.prod hL',?_⟩
  rintro _ ⟨i,rfl⟩
  have hEq : (K ×ˢ L)ᶜ = Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
    ext p
    simp only [mem_compl_iff,mem_prod,not_and_or,mem_union,mem_preimage]
  rw [hEq]
  refine (measure_union_le _ _).trans ?_
  rw [← Measure.map_apply measurable_fst hK.measurableSet.compl,
    ← Measure.map_apply measurable_snd hL'.measurableSet.compl,hL i,hR i,← ENNReal.add_halves ε]
  exact add_le_add (hKp ρ (mem_singleton _)) (hLp κ (mem_singleton _))

/-- A tight family with convergent paired finite evaluation laws has the
corresponding weak limit on the compact-open product. -/
theorem tendsto_pairedPathLaw_of_tight_of_finset_eval
    {D E I : Type*} [TopologicalSpace D] [TopologicalSpace E]
    [SecondCountableTopology D] [SecondCountableTopology E] [LocallyCompactSpace D] [LocallyCompactSpace E]
    {l : Filter I} {μ : I → ProbabilityMeasure (C(D,ℝ) × C(E,ℝ))}
    {ν : ProbabilityMeasure (C(D,ℝ) × C(E,ℝ))}
    (hT : IsTightMeasureSet (range fun i ↦ (μ i).toMeasure))
    (h : ∀ (s : Finset D) (t : Finset E),
      Tendsto (fun i ↦ (μ i).map (fun q : C(D,ℝ) × C(E,ℝ) ↦ (s.restrict (⇑q.1),t.restrict (⇑q.2)))) l
        (𝓝 (ν.map (fun q : C(D,ℝ) × C(E,ℝ) ↦ (s.restrict (⇑q.1),t.restrict (⇑q.2)))))) :
    Tendsto μ l (𝓝 ν) := by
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
  have hm : Filter.map μ (U : Filter I) ≤ 𝓟 (range μ) :=
    le_principal_iff.mpr (mem_map.2 (Eventually.of_forall fun i ↦ mem_range_self i))
  obtain ⟨ν',_,hν' : Tendsto μ _ _⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (hm.trans (monotone_principal subset_closure))
  have hEq : ν' = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    apply measure_eq_of_map_finset_eval_pair_eq
    intro s t
    let A (q : C(D,ℝ)) (i : s) := q i
    let B (q : C(E,ℝ)) (j : t) := q j
    have hA : Continuous A := continuous_pi fun i ↦ continuous_eval_const i.1
    have hB : Continuous B := continuous_pi fun j ↦ continuous_eval_const j.1
    have he : Continuous (fun q : C(D,ℝ) × C(E,ℝ) ↦ (A q.1,B q.2)) :=
      (hA.comp continuous_fst).prodMk (hB.comp continuous_snd)
    have hMap := tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν' hν' he) ((h s t).comp hU)
    exact congrArg ProbabilityMeasure.toMeasure hMap
  exact hEq ▸ hν'

end HalfSpaceKPZ
