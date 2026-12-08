module

public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Finite multiplicative expansion by ordered distinct points -/

noncomputable section
public section

open Finset

namespace HalfSpaceKPZ.Polymer

private def embeddingImage {α : Type*} [DecidableEq α] {n : ℕ}
    (e : Fin n ↪ α) : Set.powersetCard α n :=
  ⟨univ.map e,by simp⟩

private def embeddingWithRange {α : Type*} [DecidableEq α] (n : ℕ) :
    (Fin n ↪ α) ≃ Σ S : Set.powersetCard α n, Fin n ≃ (S.val : Type _) where
  toFun e :=
    ⟨embeddingImage e,Equiv.ofBijective (fun i ↦ ⟨e i,mem_map_of_mem _ (mem_univ i)⟩) ⟨
      fun _ _ h ↦ e.injective (congrArg Subtype.val h),fun j ↦ by
        obtain ⟨i,_,hi⟩ := mem_map.mp j.property
        exact ⟨i,Subtype.ext hi⟩⟩⟩
  invFun p := p.2.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨S,e⟩
    have h : embeddingImage (e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩) = S := by
      apply Subtype.ext
      ext x
      simp only [embeddingImage,mem_map,mem_univ,true_and,Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply]
      exact ⟨fun ⟨i,h⟩ ↦ h ▸ (e i).property,fun hx ↦ ⟨e.symm ⟨x,hx⟩,by simp⟩⟩
    apply Sigma.ext h
    have hEq {A B : Set.powersetCard α n} (h' : A = B)
        (e' : Fin n ≃ (A.val : Type _)) (g' : Fin n ≃ (B.val : Type _))
        (hpt : ∀ i, (↑(e' i) : α) = (↑(g' i) : α)) : HEq e' g' := by
      subst B
      exact heq_of_eq (Equiv.ext fun i ↦ Subtype.ext (hpt i))
    exact hEq h _ _ fun _ ↦ rfl

private theorem sum_weighted_embedding_eq {α : Type*} [Fintype α] (n : ℕ) (f : α → ℝ) :
    (∑ e : Fin n ↪ α, ∏ i, f (e i)) =
      (n.factorial:ℝ) * ∑ S : Set.powersetCard α n, ∏ i ∈ S.val, f i := by
  classical
  rw [← (embeddingWithRange n).symm.sum_comp,Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro S _
  have he (e : Fin n ≃ (S.val : Type _)) :
      (∏ i : Fin n, f (↑(e i) : α)) = ∏ i ∈ S.val, f i := by
    exact (e.prod_comp (fun j ↦ f j.val)).trans (prod_attach S.val f)
  change (∑ e : Fin n ≃ (S.val : Type _), ∏ i, f (↑(e i) : α)) = _
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  let e : Fin n ≃ (S.val : Type _) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hc : Fintype.card (Fin n ≃ (S.val : Type _)) = n.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm),Fintype.card_perm,
      Fintype.card_fin]
  rw [hc]

/-- The finite product giving the probability of retaining no points
after independent thinning expands into ordered distinct point sums. -/
theorem prod_one_sub_eq_sum_weighted_embeddings {α : Type*} [Fintype α] (f : α → ℝ) :
    (∏ i, (1-f i)) = ∑ n ∈ range (Fintype.card α+1),
      (-1:ℝ)^n * (∑ e : Fin n ↪ α, ∏ i, f (e i))/(n.factorial:ℝ) := by
  classical
  rw [prod_sub (fun _ : α ↦ (1:ℝ)) f]
  simp only [prod_const_one,mul_one]
  rw [Finset.powerset_card_biUnion (univ : Finset α),
    sum_biUnion (fun i _ j _ hij ↦ pairwise_disjoint_powersetCard (univ : Finset α) hij)]
  apply sum_congr rfl
  intro n _
  rw [sum_weighted_embedding_eq]
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hS : (univ : Finset α).powersetCard n = Finset.univ.map
      ⟨Subtype.val, (Subtype.val_injective : Function.Injective (fun s : Set.powersetCard α n ↦ s.val))⟩ := by
    ext s
    simp [mem_powersetCard]
  rw [hS,sum_map]
  simp only [Function.Embedding.coeFn_mk,Set.powersetCard.card_eq,← mul_sum]
  field_simp

end HalfSpaceKPZ.Polymer
