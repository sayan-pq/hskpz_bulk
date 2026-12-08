import SixVertexJams.RowTransfer

/-!
# Permuting commuting spectral rows and reflecting the grid

The train argument commutes the row transfers. Anti-diagonal reflection
interchanges rows and columns, so the same calculation gives column
symmetry on the domain of nonzero crossing scalars.
-/

namespace SixVertexJams

open scoped BigOperators

noncomputable section

namespace Transfer

def listChain {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List (Kernel ι)) : Kernel ι :=
  l.foldr compose identity

theorem listChain_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : List (Kernel ι)} (h : a.Perm b)
    (hc : ∀ A ∈ a, ∀ B ∈ a, compose A B = compose B A) :
    listChain a = listChain b := by
  induction h with
  | nil => rfl
  | cons A hab ih =>
    have hr := ih fun X hx Y hy => hc X (List.mem_cons_of_mem A hx) Y (List.mem_cons_of_mem A hy)
    change compose A (listChain _) = compose A (listChain _)
    rw [hr]
  | swap A B l =>
    have hAB := hc B (by simp) A (by simp)
    change compose B (compose A (listChain l)) = compose A (compose B (listChain l))
    rw [← compose_assoc, hAB, compose_assoc]
  | trans h₁ h₂ ih₁ ih₂ =>
    refine (ih₁ hc).trans (ih₂ ?_)
    exact fun A hA B hB => hc A (h₁.mem_iff.mpr hA) B (h₁.mem_iff.mpr hB)

theorem chain_eq_listChain {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : Fin N → Kernel ι) : chain F = listChain (List.ofFn F) := by
  induction N with
  | zero => simp [listChain]
  | succ N ih => rw [chain_succ, List.ofFn_succ, ih]; rfl

theorem chain_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : Fin N → Kernel ι) (e : Equiv.Perm (Fin N))
    (hc : ∀ i j, compose (F i) (F j) = compose (F j) (F i)) :
    chain (F ∘ e) = chain F := by
  rw [chain_eq_listChain, chain_eq_listChain]
  apply listChain_perm (e.ofFn_comp_perm F)
  intro A hA B hB
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hB
  exact hc (e i) (e j)

def verticalChain {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) :
    Kernel (RowBits N) :=
  chain fun r => rowKernel P (xi r) zeta

/-- Permuting horizontal rapidities commutes the finite transfer product. -/
theorem verticalChain_perm {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (e : Equiv.Perm (Fin N)) :
    verticalChain P (xi ∘ e) zeta = verticalChain P xi zeta := by
  exact chain_perm (fun i => rowKernel P (xi i) zeta) e
    (fun i j => rowKernel_commute_all P (xi i) (xi j) zeta)

end Transfer

namespace Inhomogeneous

def reverse (N : ℕ) : Equiv.Perm (Fin N) :=
  Function.Involutive.toPerm Fin.rev Fin.rev_rev

@[simp] theorem reverse_apply {N : ℕ} (i : Fin N) : reverse N i = i.rev := rfl

private theorem reflectAntiDiagonal_spectralWeight (P : Spectral.Parameters) (z : ℝ)
    (o : Occupation) (h : o.Ice) :
    Deletion.spectralWeight P z o.reflectAntiDiagonal = Deletion.spectralWeight P z o := by
  obtain ⟨v, rfl⟩ := Vertex.occupation_surjective o h
  cases v <;> simp [Deletion.spectralWeight, Vertex.occupation, Occupation.reflectAntiDiagonal]

theorem weight_reflectAntiDiagonal {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (σ : Configuration N) :
    weight P (zeta ∘ reverse N) (xi ∘ reverse N) (Configuration.reflectAntiDiagonal N σ) =
      weight P xi zeta σ := by
  let f (p : Fin N × Fin N) :=
    Deletion.spectralWeight P (zeta p.1.rev + xi p.2.rev)
      (σ.val.reflectAntiDiagonal.occupation p.1 p.2)
  let g (p : Fin N × Fin N) :=
    Deletion.spectralWeight P (xi p.1 + zeta p.2) (σ.val.occupation p.1 p.2)
  change (∏ i : Fin N, ∏ j : Fin N, f (i,j)) = (∏ i : Fin N, ∏ j : Fin N, g (i,j))
  rw [← Fintype.prod_prod_type f, ← Fintype.prod_prod_type g]
  let e : Equiv.Perm (Fin N × Fin N) :=
    (Equiv.prodComm _ _).trans (Equiv.prodCongr (reverse N) (reverse N))
  apply Fintype.prod_equiv e
  rintro ⟨r,c⟩
  change Deletion.spectralWeight P (zeta r.rev + xi c.rev)
      (σ.val.reflectAntiDiagonal.occupation r c) =
    Deletion.spectralWeight P (xi c.rev + zeta r.rev) (σ.val.occupation c.rev r.rev)
  rw [Edges.occupy_reflectAntiDiagonal, reflectAntiDiagonal_spectralWeight _ _ _
    (σ.prop.ice _ _), add_comm (zeta r.rev)]

theorem partition_reflectAntiDiagonal {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) :
    partition P (zeta ∘ reverse N) (xi ∘ reverse N) = partition P xi zeta := by
  unfold partition
  symm
  exact Fintype.sum_equiv (Configuration.reflectAntiDiagonal N) _ _
    fun σ => (weight_reflectAntiDiagonal P xi zeta σ).symm

/-- Reduce arbitrary right-column permutations to row permutations. -/
theorem partition_column_perm_of_row_perm {N : ℕ} (P : Spectral.Parameters)
    (xi zeta : Fin N → ℝ) (e : Equiv.Perm (Fin N))
    (row_perm : ∀ (x y : Fin N → ℝ) (p : Equiv.Perm (Fin N)),
      partition P (x ∘ p) y = partition P x y) :
    partition P xi (zeta ∘ e) = partition P xi zeta := by
  let p := ((reverse N).trans e).trans (reverse N)
  have he : (zeta ∘ e) ∘ reverse N = (zeta ∘ reverse N) ∘ p := by
    funext j
    change zeta (e j.rev) = zeta ((e j.rev).rev.rev)
    rw [Fin.rev_rev]
  rw [← partition_reflectAntiDiagonal P xi (zeta ∘ e), he, row_perm, partition_reflectAntiDiagonal]

end Inhomogeneous

end

end SixVertexJams
