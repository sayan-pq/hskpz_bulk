module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordInsertion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact size of a rank-three integral Gelfand–Tsetlin fiber -/

public section

open Finset

namespace HalfSpaceKPZ.Polymer.RankThreeIntegralArray

private def ofHidden (a b c : ℤ) : (Σ _ : ℤ, Σ _ : ℤ,ℤ) ↪ RankThreeIntegralArray where
  toFun s := ⟨a,b,c,s.1,s.2.1,s.2.2⟩
  inj' := by
    rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
    have hu := congrArg RankThreeIntegralArray.u h
    have hv := congrArg RankThreeIntegralArray.v h
    have hw := congrArg RankThreeIntegralArray.w h
    dsimp at hu hv hw
    subst_vars
    rfl

/-- All integer interlacing arrays with prescribed descending upper row. -/
def fiber (a b c : ℤ) : Finset RankThreeIntegralArray :=
  ((Icc b a).sigma fun u ↦ (Icc c b).sigma fun v ↦ Icc v u).map (ofHidden a b c)

theorem mem_fiber_iff {a b c : ℤ} {x : RankThreeIntegralArray} :
    x ∈ fiber a b c ↔ x.Interlaces ∧ x.x₀=a ∧ x.x₁=b ∧ x.x₂=c := by
  rw [fiber,mem_map]
  constructor
  · rintro ⟨⟨u,v,w⟩,h,rfl⟩
    have hu := (mem_sigma.mp h).1
    have h' := (mem_sigma.mp h).2
    have hv := (mem_sigma.mp h').1
    have hw := (mem_sigma.mp h').2
    rw [mem_Icc] at hu hv hw
    exact ⟨⟨hv.1,hv.2,hu.1,hu.2,hw.1,hw.2⟩,rfl,rfl,rfl⟩
  · rintro ⟨⟨hcv,hvb,hbu,hua,hvw,hwu⟩,h₀,h₁,h₂⟩
    refine ⟨⟨x.u,x.v,x.w⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨h₁ ▸ hbu,h₀ ▸ hua⟩,
      mem_sigma.mpr ⟨mem_Icc.mpr ⟨h₂ ▸ hcv,h₁ ▸ hvb⟩,mem_Icc.mpr ⟨hvw,hwu⟩⟩⟩,?_⟩
    cases x
    dsimp [ofHidden] at *
    subst_vars
    rfl

private theorem twice_sum_integer_interval (a b : ℤ) :
    2*(∑ r ∈ Icc a b, (r:ℝ)) = ((Icc a b).card:ℝ)*((a:ℝ)+(b:ℝ)) := by
  have hReflect : (∑ r ∈ Icc a b, ((a+b-r:ℤ):ℝ)) = ∑ r ∈ Icc a b, (r:ℝ) := by
    apply Finset.sum_bij (fun r _ ↦ a+b-r)
    · intro r hr
      rw [mem_Icc] at hr ⊢
      omega
    · intro r hr s hs h
      omega
    · intro r hr
      have hmem : a+b-r ∈ Icc a b := by
        rw [mem_Icc] at hr ⊢
        omega
      exact ⟨a+b-r,hmem,by omega⟩
    · intro r hr
      rfl
  calc
    2*(∑ r ∈ Icc a b, (r:ℝ)) = (∑ r ∈ Icc a b, (r:ℝ)) + (∑ r ∈ Icc a b, ((a+b-r:ℤ):ℝ)) := by
      rw [hReflect]
      ring
    _ = ∑ _r ∈ Icc a b, ((a:ℝ)+(b:ℝ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      push_cast
      ring
    _ = _ := by simp

/-- The rank-three integer fiber has size equal to one half of the
Vandermonde of the row shifted to a strictly ordered configuration. -/
theorem twice_card_fiber (a b c : ℤ) (h₁ : b ≤ a) (h₂ : c ≤ b) :
    2*((fiber a b c).card:ℝ) =
      ((a:ℝ)-b+1)*((b:ℝ)-c+1)*((a:ℝ)-c+2) := by
  let I := Icc b a
  let J := Icc c b
  have hI : (I.card:ℝ) = (a:ℝ)-b+1 := by
    change ((Icc b a).card:ℝ) = _
    have h := Int.card_Icc_of_le b a (show b ≤ a+1 by omega)
    exact_mod_cast (show (((Icc b a).card:ℕ):ℤ) = a-b+1 by omega)
  have hJ : (J.card:ℝ) = (b:ℝ)-c+1 := by
    change ((Icc c b).card:ℝ) = _
    have h := Int.card_Icc_of_le c b (show c ≤ b+1 by omega)
    exact_mod_cast (show (((Icc c b).card:ℕ):ℤ) = b-c+1 by omega)
  have hCards : ((fiber a b c).card:ℝ) = ∑ u ∈ I, ∑ v ∈ J, ((u:ℝ)-v+1) := by
    rw [fiber,card_map,card_sigma]
    push_cast
    apply sum_congr rfl
    intro u hu
    rw [card_sigma]
    push_cast
    apply sum_congr rfl
    intro v hv
    have hu' := (mem_Icc.mp hu).1
    have hv' := (mem_Icc.mp hv).2
    have h := Int.card_Icc_of_le v u (show v ≤ u+1 by omega)
    exact_mod_cast (show (((Icc v u).card:ℕ):ℤ) = u-v+1 by omega)
  have hInner (u : ℤ) : (∑ v ∈ J, ((u:ℝ)-v+1)) = (J.card:ℝ)*((u:ℝ)+1) - ∑ v ∈ J, (v:ℝ) := by
    calc
      _ = ∑ v ∈ J, ((u:ℝ)+1-v) := by apply sum_congr rfl; intro v _; ring
      _ = _ := by simp [sum_sub_distrib]
  have hOuter : (∑ u ∈ I, ∑ v ∈ J, ((u:ℝ)-v+1)) =
      (J.card:ℝ)*((∑ u ∈ I, (u:ℝ))+(I.card:ℝ)) - (I.card:ℝ)*(∑ v ∈ J, (v:ℝ)) := by
    simp_rw [hInner,sum_sub_distrib,← mul_sum,sum_add_distrib]
    simp
  have hSumI := twice_sum_integer_interval b a
  have hSumJ := twice_sum_integer_interval c b
  change 2*(∑ u ∈ I, (u:ℝ)) = (I.card:ℝ)*((b:ℝ)+a) at hSumI
  change 2*(∑ v ∈ J, (v:ℝ)) = (J.card:ℝ)*((c:ℝ)+b) at hSumJ
  rw [hCards,hOuter]
  rw [show (∑ u ∈ I, (u:ℝ)) = (I.card:ℝ)*((b:ℝ)+a)/2 by linarith only [hSumI],
    show (∑ v ∈ J, (v:ℝ)) = (J.card:ℝ)*((c:ℝ)+b)/2 by linarith only [hSumJ],hI,hJ]
  ring

/-- The fiber with the predecessor upper row of an upper increment. -/
def precedingFiber (z : RankThreeIntegralArray) (j : Fin 3) : Finset RankThreeIntegralArray :=
  fiber (z.x₀-(if j=0 then 1 else 0)) (z.x₁-(if j=1 then 1 else 0)) (z.x₂-(if j=2 then 1 else 0))

private theorem mem_precedingFiber_iff (z : RankThreeIntegralArray) (j : Fin 3)
    (x : RankThreeIntegralArray) :
    x ∈ precedingFiber z j ↔ x.Interlaces ∧ ∀ k, x.upper k=z.upper k-(if k=j then 1 else 0) := by
  have hSymm (k : Fin 3) : (k=j) ↔ (j=k) := eq_comm
  rw [precedingFiber,mem_fiber_iff]
  constructor
  · rintro ⟨hx,h₀,h₁,h₂⟩
    refine ⟨hx,?_⟩
    intro k
    fin_cases k
    · simpa [upper,hSymm] using h₀
    · simpa [upper,hSymm] using h₁
    · simpa [upper,hSymm] using h₂
  · rintro ⟨hx,h⟩
    exact ⟨hx,by simpa [upper,hSymm] using h 0,by simpa [upper,hSymm] using h 1,
      by simpa [upper,hSymm] using h 2⟩

/-- All old array-letter pairs that route their added box to `j`. -/
def routedPairs (z : RankThreeIntegralArray) (j : Fin 3) : Finset (RankThreeIntegralArray × Fin 3) :=
  ((precedingFiber z j).product univ).filter fun p ↦ (p.1.insert p.2).2=j

/-- The numerator for a uniform letter and a uniform predecessor fiber is
exactly the new fiber size. The denominator is three times the old size. -/
theorem card_routedPairs (z : RankThreeIntegralArray) (j : Fin 3) (hj : z.CanRemove j) :
    (routedPairs z j).card = (fiber z.x₀ z.x₁ z.x₂).card := by
  have hSource (p : RankThreeIntegralArray × Fin 3) :
      p ∈ routedPairs z j ↔ p.1.Interlaces ∧
        (∀ k, p.1.upper k=z.upper k-(if k=j then 1 else 0)) ∧ (p.1.insert p.2).2=j := by
    rw [routedPairs,mem_filter]
    change (p ∈ precedingFiber z j ×ˢ (univ : Finset (Fin 3)) ∧ (p.1.insert p.2).2=j) ↔ _
    simp only [Finset.mem_product,mem_univ,and_true,mem_precedingFiber_iff,and_assoc]
  have hTarget (x : RankThreeIntegralArray) :
      (x.Interlaces ∧ x.upper=z.upper) ↔ x ∈ fiber z.x₀ z.x₁ z.x₂ := by
    rw [mem_fiber_iff]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨hx,h₀,h₁,h₂⟩
      refine ⟨hx,funext ?_⟩
      intro k
      fin_cases k <;> simp [upper,h₀,h₁,h₂]
  let e := (Equiv.subtypeEquivRight hSource).trans ((insertionFiberEquiv z j hj).trans (Equiv.subtypeEquivRight hTarget))
  simpa only [Fintype.card_coe] using Fintype.card_congr e

private def shiftedVandermonde (a b c : ℤ) : ℝ :=
  ((a:ℝ)-b+1)*((b:ℝ)-c+1)*((a:ℝ)-c+2)

/-- The uniform letter transition on the upper row is a Doob transition.
The ordinary probability is the ratio of the two shifted Vandermondes
times the probability `1/3` of a letter. -/
theorem routedProbability_eq_shiftedVandermonde
    (z : RankThreeIntegralArray) (j : Fin 3) (h₁ : z.x₁≤z.x₀) (h₂ : z.x₂≤z.x₁)
    (hj : z.CanRemove j) :
    let a := z.x₀-(if j=0 then 1 else 0)
    let b := z.x₁-(if j=1 then 1 else 0)
    let c := z.x₂-(if j=2 then 1 else 0)
    ((routedPairs z j).card:ℝ)/(3*((precedingFiber z j).card:ℝ)) =
      (((z.x₀:ℝ)-z.x₁+1)*((z.x₁:ℝ)-z.x₂+1)*((z.x₀:ℝ)-z.x₂+2)) /
        (3*(((a:ℝ)-b+1)*((b:ℝ)-c+1)*((a:ℝ)-c+2))) := by
  intro a b c
  have h₁' : b≤a := by
    fin_cases j <;> norm_num [a,b,CanRemove] at hj ⊢ <;> omega
  have h₂' : c≤b := by
    fin_cases j <;> norm_num [b,c,CanRemove] at hj ⊢ <;> omega
  have hNew : 2*((fiber z.x₀ z.x₁ z.x₂).card:ℝ) = shiftedVandermonde z.x₀ z.x₁ z.x₂ :=
    twice_card_fiber _ _ _ h₁ h₂
  have hOld : 2*((precedingFiber z j).card:ℝ) = shiftedVandermonde a b c :=
    twice_card_fiber _ _ _ h₁' h₂'
  change _ = shiftedVandermonde z.x₀ z.x₁ z.x₂/(3*shiftedVandermonde a b c)
  rw [card_routedPairs z j hj,← hNew,← hOld,
    show 3*(2*((precedingFiber z j).card:ℝ)) = 2*(3*((precedingFiber z j).card:ℝ)) by ring,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

end HalfSpaceKPZ.Polymer.RankThreeIntegralArray
