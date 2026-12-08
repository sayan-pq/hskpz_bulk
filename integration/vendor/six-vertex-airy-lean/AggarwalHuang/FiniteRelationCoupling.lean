import SixVertexJams.Coupling

/-!
# A finite coupling on a relation with a quantitative defect

A bipartite relation can be used as an order by adding reflexive
edges and keeping the two sides disjoint. Two extra vertices store
the possible defect, so the finite Strassen theorem applies.
-/

namespace AggarwalHuang

open SixVertexJams.Coupling
open scoped Classical

noncomputable section

private abbrev CouplingNode (α β : Type*) := Option α ⊕ Option β

private def couplingNodeLE {α β : Type*} (R : α → β → Prop) :
    CouplingNode α β → CouplingNode α β → Prop
  | .inl x, .inl y => x=y
  | .inr x, .inr y => x=y
  | .inl (some x), .inr (some y) => R x y
  | .inl none, .inr _ => True
  | .inl _, .inr none => True
  | .inr _, .inl _ => False

private def couplingNodePreorder {α β : Type*} (R : α → β → Prop) : Preorder (CouplingNode α β) where
  le := couplingNodeLE R
  le_refl := fun x => by
    rcases x with x|x <;> cases x <;> simp [couplingNodeLE]
  le_trans := fun a b c => by
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;>
      simp only [couplingNodeLE, false_implies, implies_true]
    all_goals first
      | exact Eq.trans
      | rintro rfl h; exact h
      | rintro h rfl; exact h

/-- A nonnegative subcoupling supported on an arbitrary relation.
Its mass loss is bounded by the defect in the finite Hall inequality. -/
theorem exists_finite_subcoupling_of_Hall {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) (p : α → ℝ) (q : β → ℝ) {ε : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hε : 0 ≤ ε)
    (hpMass : ∑ i, p i=1) (hqMass : ∑ j, q j=1)
    (hHall : ∀ A : Finset α, (∑ i ∈ A, p i) ≤
      (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ A, R i j), q j)+ε) :
    ∃ w : α → β → ℝ,
      (∀ i j, 0 ≤ w i j) ∧ (∀ i j, ¬R i j → w i j=0) ∧
      (∀ i, ∑ j, w i j ≤ p i) ∧ (∀ j, ∑ i, w i j ≤ q j) ∧
      1-ε ≤ ∑ i, ∑ j, w i j := by
  let X := CouplingNode α β
  letI : Preorder X := couplingNodePreorder R
  let left (i : Option α) : X := .inl i
  let right (j : Option β) : X := .inr j
  let P : X → ℝ := Sum.elim (fun i => i.elim ε p) (fun _ => 0)
  let Q : X → ℝ := Sum.elim (fun _ => 0) (fun j => j.elim ε q)
  have hP : ∀ x : X, 0 ≤ P x := by
    rintro (i|i)
    · cases i <;> first | exact hε | exact hp _
    · exact le_rfl
  have hQ : ∀ x : X, 0 ≤ Q x := by
    rintro (i|i)
    · exact le_rfl
    · cases i <;> first | exact hε | exact hq _
  have hP₁ : (∑ x : X, P x) = 1+ε := by
    simp only [P,X,CouplingNode,Fintype.sum_sum_type,Fintype.sum_option,Sum.elim_inl,
      Sum.elim_inr,Option.elim_none,Option.elim_some,Finset.sum_const_zero,add_zero,hpMass]
    ring
  have hQ₁ : (∑ x : X, Q x) = 1+ε := by
    simp only [Q,X,CouplingNode,Fintype.sum_sum_type,Fintype.sum_option,Sum.elim_inl,
      Sum.elim_inr,Option.elim_none,Option.elim_some,Finset.sum_const_zero,zero_add,hqMass]
    ring
  have hOrder : IncreasingEventOrder P Q := by
    intro E hE hUp
    let A := Finset.univ.filter (fun i : α => E (left (some i)))
    let B := Finset.univ.filter (fun j : β => E (right (some j)))
    have hPL : (∑ x ∈ Finset.univ.filter E, P x) =
        (∑ i ∈ A, p i)+ if E (left none) then ε else 0 := by
      simp only [Finset.sum_filter,P,X,CouplingNode,Fintype.sum_sum_type,Fintype.sum_option,Sum.elim_inl,
        Sum.elim_inr,Option.elim_none,Option.elim_some,ite_self,Finset.sum_const_zero,add_zero,A,left]
      ring
    have hQR : (∑ x ∈ Finset.univ.filter E, Q x) =
        (∑ j ∈ B, q j)+ if E (right none) then ε else 0 := by
      simp only [Finset.sum_filter,Q,X,CouplingNode,Fintype.sum_sum_type,Fintype.sum_option,Sum.elim_inl,
        Sum.elim_inr,Option.elim_none,Option.elim_some,ite_self,Finset.sum_const_zero,zero_add,B,right]
      ring
    rw [hPL,hQR]
    by_cases hFrom : E (left none)
    · have hAny (j : Option β) : left none ≤ right j := by cases j <;> exact True.intro
      have hR (j : Option β) : E (right j) := hUp (hAny j) hFrom
      have hB : B=Finset.univ := by ext j; simp [B,hR]
      rw [if_pos hFrom,if_pos (hR none),hB,hqMass]
      exact add_le_add_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => hp i)).trans_eq hpMass) _
    rw [if_neg hFrom,add_zero]
    by_cases hA : A.Nonempty
    · obtain ⟨i,hi⟩ := hA
      have hEdge : left (some i) ≤ right none := True.intro
      have hSink : E (right none) := hUp hEdge (Finset.mem_filter.mp hi).2
      rw [if_pos hSink]
      refine (hHall A).trans (add_le_add_left ?_ _)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hq j)
      intro j hj
      obtain ⟨i,hi,hij⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUp (show left (some i) ≤ right (some j) from hij)
        (Finset.mem_filter.mp hi).2⟩
    have hEmpty : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [hEmpty,Finset.sum_empty]
    exact add_nonneg (Finset.sum_nonneg (fun j _ => hq j)) (by split_ifs <;> positivity)
  obtain ⟨w,hw⟩ := exists_orderedCoupling hP hQ (hP₁.trans hQ₁.symm) hOrder
  let a (i : α) (j : β) := w (left (some i)) (right (some j))
  have hToLeft (x : X) (i : Option α) : w x (left i)=0 := by
    have hCap := Finset.single_le_sum (f := fun y : X => w y (left i))
      (fun y _ => hw.nonneg y (left i)) (Finset.mem_univ x)
    rw [hw.right (left i)] at hCap
    exact hCap.antisymm (hw.nonneg x (left i))
  have hFromRight (j : Option β) (x : X) : w (right j) x=0 := by
    have hCap := Finset.single_le_sum (f := fun y : X => w (right j) y)
      (fun y _ => hw.nonneg (right j) y) (Finset.mem_univ x)
    rw [hw.left (right j)] at hCap
    exact hCap.antisymm (hw.nonneg (right j) x)
  have hRow (i : α) : w (left (some i)) (right none)+(∑ j, a i j)=p i := by
    have h := hw.left (left (some i))
    simpa only [X,CouplingNode,Fintype.sum_sum_type,Fintype.sum_option,hToLeft,Finset.sum_const_zero,
      zero_add,a,P,left,right,Sum.elim_inl,Option.elim_some] using h
  have hCol (j : β) : w (left none) (right (some j))+(∑ i, a i j)=q j := by
    have h := hw.right (right (some j))
    simpa only [X,CouplingNode,Fintype.sum_sum_type,Fintype.sum_option,hFromRight,Finset.sum_const_zero,
      add_zero,a,Q,left,right,Sum.elim_inr,Option.elim_some] using h
  have hLoss : (∑ i : α, w (left (some i)) (right none)) ≤ ε := by
    have h := hw.right (right none)
    have he : w (left none) (right none)+(∑ i : α, w (left (some i)) (right none))=ε := by
      simpa only [X,CouplingNode,Fintype.sum_sum_type,Fintype.sum_option,hFromRight,Finset.sum_const_zero,
        add_zero,Q,left,right,Sum.elim_inr,Option.elim_none] using h
    exact (le_add_of_nonneg_left (hw.nonneg _ _)).trans_eq he
  refine ⟨a,fun _ _ => hw.nonneg _ _,fun i j hij => hw.support _ _ hij,fun i => ?_,fun j => ?_,?_⟩
  · exact (le_add_of_nonneg_left (hw.nonneg _ _)).trans_eq (hRow i)
  · exact (le_add_of_nonneg_left (hw.nonneg _ _)).trans_eq (hCol j)
  · have h := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset α)) => hRow i)
    rw [Finset.sum_add_distrib,hpMass] at h
    linarith only [h,hLoss]

private theorem cancel_residual_mul_div {γ : Type*} [Fintype γ] {d : ℝ} (f : γ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hSum : ∑ i, f i=d) (i : γ) : f i*d/d=f i := by
  by_cases hd₀ : d=0
  · have h := (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)).trans_eq
      (hSum.trans hd₀)
    rw [h.antisymm (hf i),zero_mul,zero_div]
  · exact mul_div_cancel_right₀ _ hd₀

/-- Complete the finite subcoupling by independently matching the
two unused marginals. The supported mass remains at least `1-ε`. -/
theorem exists_finite_coupling_of_Hall {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) (p : α → ℝ) (q : β → ℝ) {ε : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hε : 0 ≤ ε)
    (hpMass : ∑ i, p i=1) (hqMass : ∑ j, q j=1)
    (hHall : ∀ A : Finset α, (∑ i ∈ A, p i) ≤
      (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ A, R i j), q j)+ε) :
    ∃ w : α → β → ℝ,
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = p i) ∧ (∀ j, ∑ i, w i j = q j) ∧
      1-ε ≤ ∑ i, ∑ j ∈ Finset.univ.filter (R i), w i j := by
  obtain ⟨w,hw,hSupport,hL,hR,hMass⟩ :=
    exists_finite_subcoupling_of_Hall R p q hp hq hε hpMass hqMass hHall
  let l (i : α) := p i-∑ j, w i j
  let r (j : β) := q j-∑ i, w i j
  let d := 1-∑ i, ∑ j, w i j
  let v (i : α) (j : β) := w i j+l i*r j/d
  have hl (i : α) : 0 ≤ l i := sub_nonneg.mpr (hL i)
  have hr (j : β) : 0 ≤ r j := sub_nonneg.mpr (hR j)
  have hld : (∑ i, l i)=d := by simp only [l,d,Finset.sum_sub_distrib,hpMass]
  have hrd : (∑ j, r j)=d := by
    simp only [r,d,Finset.sum_sub_distrib,hqMass]
    rw [Finset.sum_comm]
  have hd : 0 ≤ d := hld ▸ Finset.sum_nonneg (fun i _ => hl i)
  refine ⟨v,fun _ _ => add_nonneg (hw _ _) (div_nonneg (mul_nonneg (hl _) (hr _)) hd),?_,?_,?_⟩
  · intro i
    simp only [v,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,hrd,cancel_residual_mul_div l hl hld]
    dsimp only [l]
    ring
  · intro j
    simp only [v,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,hld,mul_comm d,
      cancel_residual_mul_div r hr hrd]
    dsimp only [r]
    ring
  · refine hMass.trans ?_
    apply Finset.sum_le_sum
    intro i _
    have h := Finset.sum_subset (f := w i) (Finset.filter_subset (R i) Finset.univ) (fun j _ hj => by
      apply hSupport
      intro hR
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR⟩))
    rw [← h]
    exact Finset.sum_le_sum (fun j _ => le_add_of_nonneg_right (div_nonneg (mul_nonneg (hl i) (hr j)) hd))

end
end AggarwalHuang
