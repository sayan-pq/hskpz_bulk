module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeFiberCount
public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordSweep
public import HalfSpaceKPZ.Polymer.OConnellYorDysonPoissonization

/-! # The rank-three word-insertion intertwining with the Dyson jump chain -/

noncomputable section
public section

open Finset Function MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace HalfSpaceKPZ.Polymer

/-- Reverse the increasing strict particle row and remove its staircase. -/
@[expose] def rankThreeShapeOfLevels (v : Fin 3 → ℕ) : RankThreeIntegralArray :=
  ⟨(v 2:ℤ)-2,(v 1:ℤ)-1,v 0,0,0,0⟩

/-- Hidden arrays with a fixed strictly ordered upper particle row. -/
@[expose] def rankThreeParticleFiber (a : OYParticleConfiguration 3) : Finset RankThreeIntegralArray :=
  let z := rankThreeShapeOfLevels a.level
  RankThreeIntegralArray.fiber z.x₀ z.x₁ z.x₂

/-- Uniform averaging over the hidden integer arrays of a given upper row. -/
@[expose] def rankThreeFiberMean (a : OYParticleConfiguration 3)
    (F : RankThreeIntegralArray → ℝ) : ℝ :=
  (∑ q ∈ rankThreeParticleFiber a, F q) / ((rankThreeParticleFiber a).card:ℝ)

/-- Independent uniform choice of the next letter, followed by insertion. -/
@[expose] def rankThreeWordStep (F : RankThreeIntegralArray → ℝ) (x : RankThreeIntegralArray) : ℝ :=
  (∑ i : Fin 3, F (x.insert i).1)/3

private theorem rankThreeShapeOfLevels_order (v : Fin 3 → ℕ) :
    StrictMono v ↔ let z := rankThreeShapeOfLevels v; z.x₂≤z.x₁ ∧ z.x₁≤z.x₀ := by
  rw [Fin.strictMono_iff_lt_succ,Fin.forall_fin_two]
  change (v 0 < v 1 ∧ v 1 < v 2) ↔ ((v 0:ℤ) ≤ (v 1:ℤ)-1 ∧ (v 1:ℤ)-1 ≤ (v 2:ℤ)-2)
  omega

private theorem rankThreeShapeOfLevels_upper (v : Fin 3 → ℕ) (k : Fin 3) :
    (rankThreeShapeOfLevels v).upper k = (v k.rev:ℤ)-(k.rev.val:ℤ) := by
  fin_cases k <;> rfl

private theorem rankThreeShapeOfLevels_succ_upper (a : OYParticleConfiguration 3) (i k : Fin 3) :
    (rankThreeShapeOfLevels (oySuccessorLevels a i)).upper k =
      (rankThreeShapeOfLevels a.level).upper k+(if k=i.rev then 1 else 0) := by
  rw [rankThreeShapeOfLevels_upper,rankThreeShapeOfLevels_upper]
  by_cases h : k=i.rev
  · have hk : k.rev=i := by rw [h,Fin.rev_rev]
    rw [ite_eq_left h,hk,oySuccessorLevels,Function.update_self,Nat.cast_add,Nat.cast_one]
    ring
  · have hk : k.rev≠i := by intro he; exact h (by rw [← he,Fin.rev_rev])
    rw [ite_eq_right h,oySuccessorLevels,Function.update_of_ne hk,add_zero]

private theorem rankThreeShapeOfLevels_succ_canRemove (a : OYParticleConfiguration 3) (i : Fin 3) :
    (rankThreeShapeOfLevels (oySuccessorLevels a i)).CanRemove i.rev := by
  have h₀ : a.level 0<a.level 1 := a.strictMono (by decide)
  have h₁ : a.level 1<a.level 2 := a.strictMono (by decide)
  fin_cases i <;> norm_num [rankThreeShapeOfLevels,RankThreeIntegralArray.CanRemove,
    oySuccessorLevels,Function.update,Fin.rev] <;> omega

private theorem rankThree_fiber_mem_iff (z q : RankThreeIntegralArray) :
    q ∈ RankThreeIntegralArray.fiber z.x₀ z.x₁ z.x₂ ↔ q.Interlaces ∧ q.upper=z.upper := by
  rw [RankThreeIntegralArray.mem_fiber_iff]
  constructor
  · rintro ⟨h,h₀,h₁,h₂⟩
    refine ⟨h,funext ?_⟩
    intro k
    fin_cases k <;> simp [RankThreeIntegralArray.upper,h₀,h₁,h₂]
  · rintro ⟨h,hrow⟩
    exact ⟨h,congrFun hrow 0,congrFun hrow 1,congrFun hrow 2⟩

/-- The weighted count of all pairs routed to a prescribed upper slot
is exactly the unweighted sum over its destination fiber. -/
theorem sum_rankThreeWordStep_routed (a : OYParticleConfiguration 3) (i : Fin 3)
    (F : RankThreeIntegralArray → ℝ) :
    let z := rankThreeShapeOfLevels (oySuccessorLevels a i)
    (∑ p ∈ ((rankThreeParticleFiber a).product (univ : Finset (Fin 3))).filter
        (fun p ↦ (p.1.insert p.2).2=i.rev), F (p.1.insert p.2).1) =
      ∑ q ∈ RankThreeIntegralArray.fiber z.x₀ z.x₁ z.x₂, F q := by
  intro z
  let S := ((rankThreeParticleFiber a).product (univ : Finset (Fin 3))).filter
    (fun p ↦ (p.1.insert p.2).2=i.rev)
  let U := RankThreeIntegralArray.fiber z.x₀ z.x₁ z.x₂
  have ho (p : RankThreeIntegralArray × Fin 3) : p ∈ S ↔ p.1.Interlaces ∧
      (∀ k, p.1.upper k=z.upper k-(if k=i.rev then 1 else 0)) ∧ (p.1.insert p.2).2=i.rev := by
    change (p ∈ ((rankThreeParticleFiber a) ×ˢ (univ : Finset (Fin 3))).filter _ ) ↔ _
    simp only [mem_filter,Finset.mem_product,mem_univ,and_true,rankThreeParticleFiber,rankThree_fiber_mem_iff,
      and_assoc]
    have hrow : p.1.upper = (rankThreeShapeOfLevels a.level).upper ↔
        ∀ k, p.1.upper k=z.upper k-(if k=i.rev then 1 else 0) := by
      have hk (k : Fin 3) : z.upper k-(if k=i.rev then 1 else 0) =
          (rankThreeShapeOfLevels a.level).upper k := by
        change (rankThreeShapeOfLevels (oySuccessorLevels a i)).upper k-_ = _
        rw [rankThreeShapeOfLevels_succ_upper,add_sub_cancel_right]
      simp only [hk,funext_iff]
    rw [hrow]
  let e : S ≃ U := (Equiv.subtypeEquivRight ho).trans
    ((RankThreeIntegralArray.insertionFiberEquiv z i.rev
      (rankThreeShapeOfLevels_succ_canRemove a i)).trans
        (Equiv.subtypeEquivRight (fun q ↦ (rankThree_fiber_mem_iff z q).symm)))
  have he (p : S) : (e p).val = (p.val.1.insert p.val.2).1 :=
    RankThreeIntegralArray.insertionFiberEquiv_apply_val _ _ _ _
  change (∑ p ∈ S, F (p.1.insert p.2).1) = ∑ q ∈ U, F q
  rw [← Finset.sum_attach S,← Finset.sum_attach U]
  exact Fintype.sum_equiv e _ _ fun p ↦ congrArg F (he p).symm

private theorem oyParticleVandermonde_three (a : OYParticleConfiguration 3) :
    oyParticleVandermonde a = ((a.level 1:ℝ)-a.level 0)*
      ((a.level 2:ℝ)-a.level 1)*((a.level 2:ℝ)-a.level 0) := by
  rw [oyParticleVandermonde,Matrix.det_vandermonde,Fin.prod_univ_three]
  have h₀ : Ioi (0:Fin 3) = {1,2} := by decide
  have h₁ : Ioi (1:Fin 3) = {2} := by decide
  have h₂ : Ioi (2:Fin 3) = ∅ := by decide
  simp [h₀,h₁,h₂]
  ring

/-- The size of the normalized particle fiber is one half of its Dyson
Vandermonde. -/
theorem twice_card_rankThreeParticleFiber (a : OYParticleConfiguration 3) :
    2*((rankThreeParticleFiber a).card:ℝ) = oyParticleVandermonde a := by
  rw [oyParticleVandermonde_three]
  let z := rankThreeShapeOfLevels a.level
  have h := (rankThreeShapeOfLevels_order a.level).mp a.strictMono
  change 2*((RankThreeIntegralArray.fiber z.x₀ z.x₁ z.x₂).card:ℝ) = _
  rw [RankThreeIntegralArray.twice_card_fiber _ _ _ h.2 h.1]
  simp only [rankThreeShapeOfLevels,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  ring

/-- The entire final hidden fiber remains uniform after one visible jump.
The visible backward operator is the exact three-particle Dyson step. -/
theorem rankThreeFiberMean_wordStep (a : OYParticleConfiguration 3)
    (F : RankThreeIntegralArray → ℝ) :
    rankThreeFiberMean a (rankThreeWordStep F) = oyDysonStep (fun b ↦ rankThreeFiberMean b F) a := by
  let S := (rankThreeParticleFiber a).product (univ : Finset (Fin 3))
  let G (p : RankThreeIntegralArray × Fin 3) := F (p.1.insert p.2).1
  let J (p : RankThreeIntegralArray × Fin 3) : Fin 3 := (p.1.insert p.2).2.rev
  have hSum : (∑ q ∈ rankThreeParticleFiber a, ∑ i : Fin 3, F (q.insert i).1) = ∑ p ∈ S, G p := by
    change _ = ∑ p ∈ rankThreeParticleFiber a ×ˢ (univ : Finset (Fin 3)), G p
    rw [Finset.sum_product]
  unfold rankThreeFiberMean at *
  simp only [rankThreeWordStep,← Finset.sum_div,hSum]
  rw [div_div]
  have hGroup : (∑ p ∈ S, G p) = ∑ i : Fin 3, ∑ p ∈ S.filter (fun p ↦ J p=i), G p := by
    exact (Finset.sum_fiberwise_of_maps_to (t := univ) (g := J) (fun p _ ↦ mem_univ (J p)) G).symm
  rw [hGroup,Finset.sum_div,oyDysonStep]
  apply Finset.sum_congr rfl
  intro i _
  have hFilter (p : RankThreeIntegralArray × Fin 3) : J p=i ↔ (p.1.insert p.2).2=i.rev := by
    change (p.1.insert p.2).2.rev=i ↔ _
    constructor <;> intro he
    · rw [← he,Fin.rev_rev]
    · rw [he,Fin.rev_rev]
  simp only [hFilter,S,G,sum_rankThreeWordStep_routed]
  by_cases hi : StrictMono (oySuccessorLevels a i)
  · rw [dite_eq_left hi]
    let b : OYParticleConfiguration 3 := ⟨oySuccessorLevels a i,hi⟩
    change (∑ q ∈ rankThreeParticleFiber b, F q)/(3*((rankThreeParticleFiber a).card:ℝ)) =
      oyParticleVandermonde b/((3:ℕ)*oyParticleVandermonde a)*rankThreeFiberMean b F
    have hb : ((rankThreeParticleFiber b).card:ℝ) ≠ 0 := by
      have h := twice_card_rankThreeParticleFiber b
      linarith [oyParticleVandermonde_pos b]
    have ha : ((rankThreeParticleFiber a).card:ℝ) ≠ 0 := by
      have h := twice_card_rankThreeParticleFiber a
      linarith [oyParticleVandermonde_pos a]
    rw [← twice_card_rankThreeParticleFiber a,← twice_card_rankThreeParticleFiber b]
    unfold rankThreeFiberMean
    field_simp
    norm_num
  · rw [dite_eq_right hi]
    let z := rankThreeShapeOfLevels (oySuccessorLevels a i)
    change (∑ q ∈ RankThreeIntegralArray.fiber z.x₀ z.x₁ z.x₂, F q)/_ = 0
    have hEmpty : RankThreeIntegralArray.fiber z.x₀ z.x₁ z.x₂ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ hi ?_
      obtain ⟨h,h₀,h₁,h₂⟩ := RankThreeIntegralArray.mem_fiber_iff.mp hq
      obtain ⟨hcv,hvb,hbu,hua,_,_⟩ := h
      apply (rankThreeShapeOfLevels_order _).mpr
      change z.x₂≤z.x₁ ∧ z.x₁≤z.x₀
      omega
    simp [hEmpty]

/-- After any deterministic number of independent letters, the full
array test is evaluated by the Dyson skeleton against its fiber average. -/
theorem rankThreeFiberMean_wordStep_iterate (n : ℕ) (a : OYParticleConfiguration 3)
    (F : RankThreeIntegralArray → ℝ) :
    rankThreeFiberMean a (rankThreeWordStep^[n] F) =
      oyDysonStep^[n] (fun b ↦ rankThreeFiberMean b F) a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',rankThreeFiberMean_wordStep,Function.iterate_succ_apply']
    congr 1
    exact funext ih

/-- The actual state's upper row, in shifted increasing coordinates. -/
@[expose] def rankThreeUpperParticleLevels (x : RankThreeIntegralArray) (k : Fin 3) : ℕ :=
  (x.upper k.rev+(k.val:ℤ)).toNat

theorem rankThreeUpperParticleLevels_eq_of_mem_fiber (a : OYParticleConfiguration 3)
    {x : RankThreeIntegralArray} (hx : x ∈ rankThreeParticleFiber a) :
    rankThreeUpperParticleLevels x = a.level := by
  funext k
  have h := (rankThree_fiber_mem_iff _ _).mp hx
  unfold rankThreeUpperParticleLevels
  rw [h.2,rankThreeShapeOfLevels_upper,Fin.rev_rev,sub_add_cancel,Int.toNat_natCast]

end HalfSpaceKPZ.Polymer
