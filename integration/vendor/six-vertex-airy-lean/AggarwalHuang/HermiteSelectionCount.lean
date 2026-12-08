import AggarwalHuang.HermiteLabelledMarginals
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Ordered selections from a finite collection of Dyson slices

Prescribing the time of each retained coordinate makes the number
of label choices a product of falling factorials.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal

noncomputable section

def HermiteSelections {ι : Type*} {m : ℕ} (n : ℕ) (τ : ι → Fin m) :=
  {e : ι ↪ (Fin m × Fin n) // ∀ i, (e i).1 = τ i}

noncomputable instance {ι : Type*} [Fintype ι] {m n : ℕ} {τ : ι → Fin m} :
    Fintype (HermiteSelections n τ) := by
  unfold HermiteSelections
  exact Fintype.ofFinite _

private def hermiteSelections_equiv_fibers {ι : Type*} {m n : ℕ} (τ : ι → Fin m) :
    HermiteSelections n τ ≃ ((j : Fin m) → ({i : ι // τ i = j} ↪ Fin n)) where
  toFun e j := ⟨fun i => (e.val i.val).2, by
    intro a b h
    apply Subtype.ext
    apply e.val.injective
    exact Prod.ext ((e.property a.val).trans (a.property.trans (b.property.symm.trans
      (e.property b.val).symm))) h⟩
  invFun f := ⟨((Equiv.sigmaFiberEquiv τ).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Equiv.refl (Fin m)).toEmbedding f)).trans
      (Equiv.sigmaEquivProd (Fin m) (Fin n)).toEmbedding, fun i => rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Prod.ext (e.property i).symm rfl
  right_inv f := by
    funext j
    apply Function.Embedding.ext
    intro i
    rcases i with ⟨i,hi⟩
    subst j
    rfl

/-- In each time slice, the choices are the ordered distinct
placements of its retained vertices among the available ranks. -/
theorem card_hermiteSelections {ι : Type*} [Fintype ι] {m n : ℕ}
    (τ : ι → Fin m) :
    Fintype.card (HermiteSelections n τ) =
      ∏ j : Fin m, n.descFactorial (Fintype.card {i : ι // τ i = j}) := by
  classical
  rw [Fintype.card_congr (hermiteSelections_equiv_fibers τ),Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.card_embedding_eq,Fintype.card_fin]

theorem card_fiber_eq_siteCount {ι : Type*} [Fintype ι] {m : ℕ}
    {t : Fin m → ℝ} (ht : StrictMono t) (τ : ι → Fin m) (j : Fin m) :
    Fintype.card {i : ι // τ i = j} = siteCount (t ∘ τ) (t j) := by
  rw [Fintype.card_subtype]
  simp [siteCount,ht.injective.eq_iff]

theorem siteCount_le_of_selection {ι : Type*} [Fintype ι] {m n : ℕ}
    {t : Fin m → ℝ} (ht : StrictMono t) {τ : ι → Fin m}
    (p : HermiteSelections n τ) (j : Fin m) : siteCount (t ∘ τ) (t j) ≤ n := by
  rw [← card_fiber_eq_siteCount ht τ j]
  exact (Fintype.card_le_of_embedding (hermiteSelections_equiv_fibers τ p j)).trans_eq
    (Fintype.card_fin n)

theorem exists_labelledEquiv_of_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι ↪ κ) : ∃ q : ℕ, ∃ e : (ι ⊕ Fin q) ≃ κ, ∀ i, e (Sum.inl i) = p i := by
  classical
  let R := Set.range p
  let q := Fintype.card {k : κ // k ∉ R}
  let e := (Equiv.sumCongr (Equiv.ofInjective p p.injective)
    (Fintype.equivFin {k : κ // k ∉ R}).symm).trans (Equiv.sumCompl (· ∈ R))
  exact ⟨q,e,fun _ => rfl⟩

def hermiteSelections_permuteRanks {ι : Type*} {m n : ℕ} {τ : ι → Fin m}
    (σ : Fin m → Equiv.Perm (Fin n)) : Equiv.Perm (HermiteSelections n τ) where
  toFun p := ⟨p.val.trans (Equiv.prodCongrRight σ).toEmbedding, p.property⟩
  invFun p := ⟨p.val.trans (Equiv.prodCongrRight (fun i => (σ i).symm)).toEmbedding, p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Prod.ext rfl ((σ (p.val i).1).symm_apply_apply (p.val i).2)
  right_inv p := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Prod.ext rfl ((σ (p.val i).1).apply_symm_apply (p.val i).2)

end

end AggarwalHuang
