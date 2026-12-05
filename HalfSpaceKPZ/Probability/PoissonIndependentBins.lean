module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

/-! # Aggregating independent Poisson counts over disjoint bins -/

noncomputable section
public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

private theorem poissonMeasure_zero_eq_dirac : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  cases n with
  | zero => simp [poissonMeasure_singleton]
  | succ n => simp [poissonMeasure_singleton]

/-- A finite sum of independent Poisson counts is Poisson at the sum of
its rates. -/
theorem hasLaw_finset_sum_poisson {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : I → Ω → ℕ} {r : I → ℝ≥0} (mX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (poissonMeasure (r i)) μ) (s : Finset I) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (poissonMeasure (∑ i ∈ s, r i)) μ := by
  classical
  let _ : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,poissonMeasure_zero_eq_dirac]
    exact ⟨aemeasurable_const,by simp⟩
  | @insert i s hi hS =>
    have he : (∑ j ∈ s, X j) = fun ω ↦ ∑ j ∈ s, X j ω := by funext ω; rw [Finset.sum_apply]
    have hI := hInd.indepFun_finsetSum_of_notMem mX hi
    rw [he] at hI
    have h := hI.symm.hasLaw_add_poissonMeasure (hX i) hS
    simp only [sum_insert hi]
    exact h

theorem map_pi_sigma_curry_nat {J : Type*} [Fintype J] {K : J → Type*}
    [∀ j, Fintype (K j)] (μ : (j : J) → K j → Measure ℕ) [∀ j k, IsProbabilityMeasure (μ j k)] :
    (Measure.pi (fun q : Σ j, K j ↦ μ q.1 q.2)).map
      (fun f j k ↦ f ⟨j,k⟩) = Measure.pi (fun j ↦ Measure.pi (μ j)) := by
  classical
  have mF : Measurable (fun (f : (Σ j, K j) → ℕ) j k ↦ f ⟨j,k⟩) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ measurable_pi_apply (⟨j,k⟩ : Σ j, K j)
  apply Measure.ext_of_singleton
  intro x
  have hPre : (fun (f : (Σ j, K j) → ℕ) j k ↦ f ⟨j,k⟩) ⁻¹' {x} =
      {fun q : Σ j, K j ↦ x q.1 q.2} := by
    ext f
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h
      funext q
      obtain ⟨j,k⟩ := q
      exact congrFun (congrFun h j) k
    · intro h
      funext j k
      exact congrFun h ⟨j,k⟩
  rw [Measure.map_apply mF (measurableSet_singleton x),hPre,Measure.pi_singleton,Fintype.prod_sigma]
  simp only [Measure.pi_singleton]

/-- Aggregating disjoint finite groups of independent Poisson coordinates
gives a product of Poisson laws with the corresponding total rates. -/
theorem hasLaw_disjoint_grouped_poisson {Ω I J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {X : I → Ω → ℕ} {r : I → ℝ≥0}
    (mX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (poissonMeasure (r i)) μ)
    (S : J → Finset I) (hS : Pairwise (fun j k ↦ Disjoint (S j) (S k))) :
    HasLaw (fun ω j ↦ ∑ i ∈ S j, X i ω)
      (Measure.pi fun j ↦ poissonMeasure (∑ i ∈ S j, r i)) μ := by
  classical
  let _ : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let e (q : Σ j, ↥(S j)) : I := q.2.val
  have he : Function.Injective e := by
    intro p q hpq
    obtain ⟨j,p⟩ := p
    obtain ⟨k,q⟩ := q
    have hjk : j = k := by
      by_contra hne
      have hpq' : (p:I) = (q:I) := hpq
      exact Finset.disjoint_left.mp (hS hne) p.property (hpq'.symm ▸ q.property)
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext hpq)
  let F (ω : Ω) (q : Σ j, ↥(S j)) := X (e q) ω
  let P (j : J) (i : ↥(S j)) := poissonMeasure (r i.val)
  have mF : Measurable F := Measurable.of_eval fun q ↦ mX (e q)
  have hF : μ.map F = Measure.pi (fun q : Σ j, ↥(S j) ↦ P q.1 q.2) := by
    have hInd' := hInd.precomp he
    rw [hInd'.map_fun_eq_pi_map (fun q ↦ (mX (e q)).aemeasurable)]
    simp only [P,fun q ↦ (hX (e q)).map_eq]
    rfl
  let G (ω : Ω) (j : J) (i : ↥(S j)) := X i.val ω
  let C (z : (Σ j, ↥(S j)) → ℕ) (j : J) (i : ↥(S j)) := z ⟨j,i⟩
  have mC : Measurable C := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    measurable_pi_apply (⟨j,i⟩ : Σ j, ↥(S j))
  have mG : Measurable G := mC.comp mF
  have hG : μ.map G = Measure.pi fun j ↦ Measure.pi (P j) := by
    change μ.map (C ∘ F) = _
    rw [← Measure.map_map mC mF,hF]
    exact map_pi_sigma_curry_nat P
  let U (j : J) (z : ↥(S j) → ℕ) := ∑ i, z i
  have mU (j : J) : Measurable (U j) := Measurable.of_discrete
  have hU (j : J) : (Measure.pi (P j)).map (U j) = poissonMeasure (∑ i ∈ S j, r i) := by
    have hI := iIndepFun_pi (μ := P j) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hLaw (i : ↥(S j)) : HasLaw (fun (ω : ↥(S j) → ℕ) ↦ ω i) (P j i) (Measure.pi (P j)) :=
      (measurePreserving_eval (P j) i).hasLaw
    have h := (hasLaw_finset_sum_poisson (fun i : ↥(S j) ↦ measurable_pi_apply i) hI hLaw univ).map_eq
    simpa only [U,P,Finset.sum_coe_sort] using h
  let A (x : (j : J) → ↥(S j) → ℕ) (j : J) := U j (x j)
  have mA : Measurable A := Measurable.of_eval fun j ↦ (mU j).comp (measurable_pi_apply j)
  have heq (ω : Ω) : A (G ω) = fun j ↦ ∑ i ∈ S j, X i ω := by
    funext j
    exact Finset.sum_coe_sort (S j) (fun i : I ↦ X i ω)
  refine ⟨(Measurable.of_eval fun j ↦ Finset.measurable_sum _ fun i _ ↦ mX i).aemeasurable,?_⟩
  rw [show (fun ω j ↦ ∑ i ∈ S j, X i ω) = A ∘ G from funext fun ω ↦ (heq ω).symm]
  rw [← Measure.map_map mA mG,hG]
  change (Measure.pi (fun j ↦ Measure.pi (P j))).map (fun x j ↦ U j (x j)) = _
  rw [Measure.pi_map_pi (fun j ↦ (mU j).aemeasurable)]
  simp_rw [hU]

end HalfSpaceKPZ
