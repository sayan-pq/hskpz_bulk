module

public import HalfSpaceKPZ.Polymer.AiryBridgeClosePairs

/-! # Active ranks in a bridge slab and disjoint close pairs -/

noncomputable section
public section

open Finset MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private def airyBridgeCloseEdgesIncident {n m : ℕ} (δ : ℝ) (z : AiryBridgePins n m)
    (r : Fin m) (lo hi : Fin (n+1)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ airyBridgeCloseEdge δ z r j ∧
    (j.castSucc ∈ Set.Icc lo hi ∨ j.succ ∈ Set.Icc lo hi)

/-- Number of nonisolated ranks in the inclusive rank window `[lo,hi]`
on a particular bridge slab. -/
@[expose] def airyBridgeActiveRankCount {n m : ℕ} (δ : ℝ) (z : AiryBridgePins n m)
    (r : Fin m) (lo hi : Fin (n+1)) : ℕ := by
  classical
  exact ((Finset.Icc lo hi).filter fun i ↦ ∃ j : Fin n,
    (j.castSucc = i ∨ j.succ = i) ∧ airyBridgeCloseEdge δ z r j).card

theorem measurable_airyBridgeActiveRankCount {n m : ℕ} (δ : ℝ) (r : Fin m) (lo hi : Fin (n+1)) :
    Measurable (fun z : AiryBridgePins n m ↦ airyBridgeActiveRankCount δ z r lo hi) := by
  classical
  let P (i : Fin (n+1)) (z : AiryBridgePins n m) :=
    ∃ j : Fin n, (j.castSucc = i ∨ j.succ = i) ∧ airyBridgeCloseEdge δ z r j
  have hP (i : Fin (n+1)) : MeasurableSet {z | P i z} := by
    rw [show {z | P i z} = ⋃ j : Fin n,
      {z : AiryBridgePins n m | (j.castSucc = i ∨ j.succ = i) ∧ airyBridgeCloseEdge δ z r j} by
        ext z; simp only [P,mem_ofPred_eq,mem_iUnion]]
    refine MeasurableSet.iUnion fun j ↦ ?_
    by_cases hj : j.castSucc = i ∨ j.succ = i
    · simpa only [hj,true_and] using (isClosed_airyBridgeCloseEdge δ r j).measurableSet
    · simp only [hj,false_and,Set.ofPred_false,MeasurableSet.empty]
  have he : (fun z ↦ airyBridgeActiveRankCount δ z r lo hi) =
      fun z ↦ ∑ i ∈ Finset.Icc lo hi, if P i z then (1:ℕ) else 0 := by
    funext z
    exact (Finset.sum_boole (fun i ↦ P i z) (Finset.Icc lo hi)).symm
  rw [he]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (hP i) measurable_const measurable_const

/-- Eight active ranks per requested pair suffice to find disjoint adjacent
close pairs in the same endpoint array. The window is enlarged by one
rank on each side to include edges incident on its boundary. -/
theorem airyBridgeActiveRankCount_exists_disjoint_close_pairs {n m : ℕ} {δ : ℝ}
    {z : AiryBridgePins n m} (r : Fin m) (lo hi : Fin (n+1)) (p : ℕ)
    (hBig : 8*p ≤ airyBridgeActiveRankCount δ z r lo hi) :
    ∃ t : Fin (m+1), (t = r.castSucc ∨ t = r.succ) ∧
      ∃ e : (Fin p ⊕ Fin p) ↪ Fin (n+1),
        StrictMono (fun j ↦ e (.inl j)) ∧
        (∀ j, lo.val ≤ (e j).val+1 ∧ (e j).val ≤ hi.val+1) ∧
        ∀ j, |z t (e (.inl j))-z t (e (.inr j))| ≤ δ := by
  classical
  let E := airyBridgeCloseEdgesIncident δ z r lo hi
  let W := (Finset.Icc lo hi).filter fun i ↦ ∃ j : Fin n,
    (j.castSucc = i ∨ j.succ = i) ∧ airyBridgeCloseEdge δ z r j
  have hW : W ⊆ E.image Fin.castSucc ∪ E.image Fin.succ := by
    intro i hi'
    obtain ⟨hi',j,hj,hClose⟩ := Finset.mem_filter.mp hi'
    have hInt : i ∈ Set.Icc lo hi := by rwa [Finset.mem_Icc] at hi'
    have hjE : j ∈ E := by
      simp only [E,airyBridgeCloseEdgesIncident,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨hClose,?_⟩
      rcases hj with h|h
      · exact Or.inl (h ▸ hInt)
      · exact Or.inr (h ▸ hInt)
    rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
    exact hj.elim (fun h ↦ Or.inl ⟨j,hjE,h⟩) (fun h ↦ Or.inr ⟨j,hjE,h⟩)
  have hCard : 4*p ≤ E.card := by
    have h := (Finset.card_le_card hW).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
    change 8*p ≤ W.card at hBig
    omega
  let P (a : Fin n) := |z r.castSucc a.castSucc-z r.castSucc a.succ| ≤ δ
  let L := E.filter P
  let R := E.filter fun j ↦ ¬ P j
  have hSplit : L.card+R.card = E.card := Finset.card_filter_add_card_filter_not _
  have hSide : ∃ t : Fin (m+1), (t = r.castSucc ∨ t = r.succ) ∧
      ∃ S : Finset (Fin n), 2*p ≤ S.card ∧ S ⊆ E ∧
        ∀ j ∈ S, |z t j.castSucc-z t j.succ| ≤ δ := by
    by_cases hL : 2*p ≤ L.card
    · exact ⟨r.castSucc,Or.inl rfl,L,hL,Finset.filter_subset _ _,fun _ hj ↦ (Finset.mem_filter.mp hj).2⟩
    · refine ⟨r.succ,Or.inr rfl,R,by omega,Finset.filter_subset _ _,?_⟩
      intro j hj
      have hE := (Finset.mem_filter.mp hj).1
      simp only [E,airyBridgeCloseEdgesIncident,Finset.mem_filter,Finset.mem_univ,true_and] at hE
      have he : airyBridgeCloseEdge δ z r j := hE.1
      exact he.resolve_left (Finset.mem_filter.mp hj).2
  obtain ⟨t,ht,S,hS,hSE,hGap⟩ := hSide
  let A := S.filter fun j ↦ j.val % 2 = 0
  let B := S.filter fun j ↦ j.val % 2 ≠ 0
  have hParity : A.card+B.card = S.card := Finset.card_filter_add_card_filter_not _
  obtain ⟨Q,hQS,hQ,hMod⟩ : ∃ Q : Finset (Fin n), Q ⊆ S ∧ p ≤ Q.card ∧
      ∀ j ∈ Q, ∀ l ∈ Q, j.val%2 = l.val%2 := by
    by_cases hA : p ≤ A.card
    · refine ⟨A,Finset.filter_subset _ _,hA,fun j hj l hl ↦ ?_⟩
      exact (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hl).2.symm
    · refine ⟨B,Finset.filter_subset _ _,by omega,fun j hj l hl ↦ ?_⟩
      have h₀ := (Finset.mem_filter.mp hj).2
      have h₁ := (Finset.mem_filter.mp hl).2
      omega
  obtain ⟨Z,hZQ,hZ⟩ := Finset.exists_subset_card_eq hQ
  let f (j : Fin p) := (Z.orderIsoOfFin hZ j).val
  have hf : StrictMono f := fun _ _ h ↦ (Z.orderIsoOfFin hZ).strictMono h
  have hF (j : Fin p) : f j ∈ Q := hZQ (Z.orderIsoOfFin hZ j).property
  let e₀ : Fin p ⊕ Fin p → Fin (n+1) := Sum.elim (fun j ↦ (f j).castSucc) (fun j ↦ (f j).succ)
  have he₀ : Function.Injective e₀ := by
    rintro (j|j) (l|l) h
    · exact congrArg Sum.inl (hf.injective (Fin.castSucc_injective _ h))
    · have he := congrArg Fin.val h
      change (f j).val = (f l).val+1 at he
      have hParity := hMod _ (hF j) _ (hF l)
      omega
    · have he := congrArg Fin.val h
      change (f j).val+1 = (f l).val at he
      have hParity := hMod _ (hF j) _ (hF l)
      omega
    · exact congrArg Sum.inr (hf.injective (Fin.succ_injective _ h))
  have hIncident (j : Fin p) :
      (f j).castSucc ∈ Set.Icc lo hi ∨ (f j).succ ∈ Set.Icc lo hi := by
    have hE := hSE (hQS (hF j))
    simp only [E,airyBridgeCloseEdgesIncident,Finset.mem_filter,Finset.mem_univ,true_and] at hE
    exact hE.2
  have hRange (j : Fin p) : lo.val ≤ (f j).val+1 ∧ (f j).val ≤ hi.val := by
    rcases hIncident j with h|h
    · exact ⟨Nat.le_succ_of_le h.1,h.2⟩
    · exact ⟨h.1,Nat.le_of_succ_le h.2⟩
  refine ⟨t,ht,⟨e₀,he₀⟩,fun j l h ↦ Fin.castSucc_lt_castSucc_iff.mpr (hf h),?_,
    fun j ↦ hGap _ (hQS (hF j))⟩
  rintro (j|j)
  · exact ⟨(hRange j).1,Nat.le_succ_of_le (hRange j).2⟩
  · exact ⟨Nat.le_succ_of_le (hRange j).1,Nat.succ_le_succ (hRange j).2⟩

end HalfSpaceKPZ.Polymer
