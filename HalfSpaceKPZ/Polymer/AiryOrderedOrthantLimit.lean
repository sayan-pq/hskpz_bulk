module

public import HalfSpaceKPZ.Polymer.AiryCellCountLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Joint lower orthants for the ordered lines at the Hermite edge -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A finite cell label recording membership in all selected upper rays. -/
@[expose] def airyUpperRaySignature {k q : ℕ} (s : Fin q → Fin (k+1)) (b : Fin q → ℝ) :
    (Fin (k+1) × ℝ) → Fin (Fintype.card (Fin q → Bool)) :=
  Fintype.equivFin (Fin q → Bool) ∘ upperRayCell s b

theorem measurable_airyUpperRaySignature {k q : ℕ} (s : Fin q → Fin (k+1)) (b : Fin q → ℝ) :
    Measurable (airyUpperRaySignature s b) := by
  classical
  apply (measurable_of_countable (Fintype.equivFin (Fin q → Bool))).comp
  apply Measurable.of_eval
  intro j
  have hm : MeasurableSet {p : Fin (k+1) × ℝ | p.1=s j ∧ b j < p.2} :=
    (measurable_fst (measurableSet_singleton _)).inter (measurableSet_lt measurable_const measurable_snd)
  apply measurable_to_countable'
  intro v
  cases v
  · simpa only [Set.preimage,mem_singleton_iff,upperRayCell,decide_eq_false_iff_not,compl_ofPred] using hm.compl
  · simpa only [Set.preimage,mem_singleton_iff,upperRayCell,decide_eq_true_eq] using hm

/-- Points in a queried upper ray are counted by a sum over the cells
whose membership bit for that ray is set. -/
theorem hermiteSoftEdgeCount_eq_sum_signature {k q : ℕ} (n : ℕ)
    (s : Fin q → Fin (k+1)) (b : Fin q → ℝ) (L : ℝ) (hL : ∀ j, L ≤ b j)
    (ω : ℕ → Fin (n+1) → ℝ) (j : Fin q) :
    configurationAboveCount (hermiteSoftEdgeConfiguration n ω (s j)) (b j) =
      ∑ c ∈ univ.filter (fun c ↦ (Fintype.equivFin (Fin q → Bool)).symm c j = true),
        hermiteSoftEdgeCellCounts n (fun _ ↦ L) (airyUpperRaySignature s b) ω c := by
  let x (p : Fin (k+1) × Fin (n+1)) := hermiteSoftEdgeConfiguration n ω p.1 p.2
  let e := Fintype.equivFin (Fin q → Bool)
  let label (p : Fin (k+1) × Fin (n+1)) := airyUpperRaySignature s b (p.1,x p)
  let U := univ.filter fun (p : Fin (k+1) × Fin (n+1)) ↦ p.1=s j ∧ b j < x p
  let V := univ.filter fun c ↦ e.symm c j = true
  have hSign (p : Fin (k+1) × Fin (n+1)) : e.symm (label p) j = true ↔ p.1=s j ∧ b j < x p := by
    simp only [e,label,airyUpperRaySignature,Function.comp_apply,Equiv.symm_apply_apply,upperRayCell,decide_eq_true_eq]
  have hCard : configurationAboveCount (hermiteSoftEdgeConfiguration n ω (s j)) (b j) = U.card := by
    unfold configurationAboveCount
    refine Finset.card_nbij (fun i : Fin (n+1) ↦ (s j,i)) ?_ ?_ ?_
    · intro i hi
      have hI := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨Finset.mem_univ _,rfl,hI⟩
    · intro i _ i' _ h
      exact congrArg Prod.snd h
    · intro p hp
      have h := (mem_filter.mp hp).2
      exact ⟨p.2,mem_filter.mpr ⟨Finset.mem_univ _,h.1 ▸ h.2⟩,Prod.ext h.1.symm rfl⟩
  rw [hCard]
  have hMaps (p : Fin (k+1) × Fin (n+1)) (hp : p ∈ U) : label p ∈ V :=
    mem_filter.mpr ⟨Finset.mem_univ _,(hSign p).mpr (mem_filter.mp hp).2⟩
  rw [card_eq_sum_card_fiberwise hMaps]
  apply Finset.sum_congr rfl
  intro c hc
  unfold hermiteSoftEdgeCellCounts
  congr 1
  ext p
  simp only [U,mem_filter,Finset.mem_univ,true_and]
  refine ⟨fun ⟨hp,he⟩ ↦ ⟨(hL j).trans_lt hp.2,he⟩,?_⟩
  rintro ⟨_,he⟩
  have he' : label p = c := he
  exact ⟨(hSign p).mp (by rw [he']; exact (mem_filter.mp hc).2),he⟩

/-- The exact count event encoding the joint lower orthant of selected
ordered heights. `i` consists of zero-based line ranks. -/
@[expose] def airyOrderedCountOrthant {q : ℕ} (i : Fin q → ℕ) :
    Set (Fin (Fintype.card (Fin q → Bool)) → ℕ) :=
  {N | ∀ j, (∑ c ∈ univ.filter (fun c ↦ (Fintype.equivFin (Fin q → Bool)).symm c j = true), N c) ≤ i j}

/-- Conditional on the Hermite edge estimates, every finite list of
rank-and-time queries has a convergent lower-orthant probability. The
limit is an exact event in the Airy signature-cell count law. This
formulation also permits repeated observation times. -/
theorem exists_tendsto_hermiteSoftEdge_ranked_orthant {k q : ℕ}
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) (hE : HermiteSoftEdgeConvergence t)
    (s : Fin q → Fin (k+1)) (b : Fin q → ℝ) (i : Fin q → ℕ)
    (L : ℝ) (hL : ∀ j, L ≤ b j) :
    ∃ P : ProbabilityMeasure (Fin (Fintype.card (Fin q → Bool)) → ℕ),
      (∀ z : Fin (Fintype.card (Fin q → Bool)) → ℝ, (∀ c, z c ∈ Ioo (0:ℝ) 1) →
        (∫ x, ∏ c, (z c)^(x c) ∂(P : Measure (Fin (Fintype.card (Fin q → Bool)) → ℕ))) =
          extendedAiryCountFredholm t (fun _ ↦ L) (fun p ↦ 1-z (airyUpperRaySignature s b p))) ∧
      Tendsto (fun n ↦ (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).real
        {ω | ∀ j, configurationAboveCount (hermiteSoftEdgeConfiguration n ω (s j)) (b j) ≤ i j})
        atTop (𝓝 ((P : Measure _).real (airyOrderedCountOrthant i))) := by
  let lab := airyUpperRaySignature s b
  have mlab : Measurable lab := measurable_airyUpperRaySignature s b
  obtain ⟨P,hP,hPGF⟩ := exists_tendsto_airyCellCountLaw_of_hermite t (fun _ ↦ L) ht hE lab mlab
  refine ⟨P,hPGF,?_⟩
  let A := airyOrderedCountOrthant i
  have hA : IsClopen A := ⟨by rw [← isOpen_compl_iff]; exact isOpen_discrete _, isOpen_discrete A⟩
  have hFrontier : (P : Measure _) (frontier A) = 0 := by
    rw [hA.frontier_eq,measure_empty]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP hFrontier
  have h' := (ENNReal.continuousAt_toReal (measure_ne_top (P : Measure _) A)).tendsto.comp h
  refine h'.congr fun n ↦ ?_
  change (hermiteSoftEdgeCellCountLaw n t (fun _ ↦ L) ht lab mlab : Measure _).real A = _
  have mc := measurable_hermiteSoftEdgeCellCounts n (fun _ ↦ L) lab mlab
  have mA : MeasurableSet A := (Set.to_countable A).measurableSet
  unfold Measure.real
  change (((noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map
    (hermiteSoftEdgeCellCounts n (fun _ ↦ L) lab)) A).toReal = _
  rw [Measure.map_apply mc mA]
  congr 2
  ext ω
  simp only [Set.mem_preimage,A,airyOrderedCountOrthant,mem_ofPred_eq]
  simp_rw [hermiteSoftEdgeCount_eq_sum_signature n s b L hL ω,lab]

end HalfSpaceKPZ.Polymer
