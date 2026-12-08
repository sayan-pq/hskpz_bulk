import SixVertexJams.FiniteFredholmExpansion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic

/-!
# Finite Fredholm coefficients in ordered-tuple form
-/

namespace SixVertexJams

noncomputable section

private def embeddingImage {n : ℕ} {ι : Type*} [DecidableEq ι] (e : Fin n ↪ ι) : Finset ι :=
  Finset.univ.image e

private theorem embeddingImage_card {n : ℕ} {ι : Type*} [DecidableEq ι] (e : Fin n ↪ ι) :
    (embeddingImage e).card = n := by
  rw [embeddingImage, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]

private def embeddingToImage {n : ℕ} {ι : Type*} [DecidableEq ι] (e : Fin n ↪ ι) :
    Fin n ≃ embeddingImage e :=
  Equiv.ofBijective (fun i => ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (by
    constructor
    · intro i j h
      exact e.injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩)

private def embeddingFromImage {n : ℕ} {ι : Type*} [LinearOrder ι]
    (S : {S : Finset ι // S.card = n}) (σ : Equiv.Perm (Fin n)) : Fin n ↪ ι :=
  σ.toEmbedding.trans ((S.val.orderIsoOfFin S.property).toEquiv.toEmbedding.trans
    (Function.Embedding.subtype _))

private theorem embeddingImage_fromImage {n : ℕ} {ι : Type*} [LinearOrder ι]
    (S : {S : Finset ι // S.card = n}) (σ : Equiv.Perm (Fin n)) :
    embeddingImage (embeddingFromImage S σ) = S.val := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    change ((S.val.orderIsoOfFin S.property) (σ i)).val = x at hi
    exact hi ▸ ((S.val.orderIsoOfFin S.property) (σ i)).property
  · intro hx
    let i := σ.symm ((S.val.orderIsoOfFin S.property).symm ⟨x, hx⟩)
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    change ((S.val.orderIsoOfFin S.property) (σ i)).val = x
    dsimp [i]
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val ((S.val.orderIsoOfFin S.property).apply_symm_apply ⟨x, hx⟩)

private def embeddingImagePermutationEquiv (ι : Type*) [LinearOrder ι] (n : ℕ) :
    ({S : Finset ι // S.card = n} × Equiv.Perm (Fin n)) ≃ (Fin n ↪ ι) :=
  Equiv.ofBijective (fun p => embeddingFromImage p.1 p.2) (by
    constructor
    · rintro ⟨S, σ⟩ ⟨T, τ⟩ h
      have he : S = T := Subtype.ext (by simpa only [embeddingImage_fromImage] using congrArg embeddingImage h)
      subst T
      congr 1
      apply Equiv.ext
      intro i
      apply (S.val.orderIsoOfFin S.property).injective
      apply Subtype.ext
      exact congrArg (fun e : Fin n ↪ ι => e i) h
    · intro x
      let S : {S : Finset ι // S.card = n} := ⟨embeddingImage x, embeddingImage_card x⟩
      let σ : Equiv.Perm (Fin n) :=
        (embeddingToImage x).trans (S.val.orderIsoOfFin S.property).symm.toEquiv
      refine ⟨(S, σ), Function.Embedding.ext fun i => ?_⟩
      change ((S.val.orderIsoOfFin S.property) ((S.val.orderIsoOfFin S.property).symm
        (embeddingToImage x i))).val = x i
      rw [OrderIso.apply_symm_apply]
      rfl)

/-- Summing the determinants over all ordered tuples multiplies each
unordered principal minor of size n by n!. -/
theorem sum_tupleDet_eq_factorial_mul_principalMinors {ι R : Type*}
    [Fintype ι] [LinearOrder ι] [CommRing R] (K : Matrix ι ι R) (n : ℕ) :
    (∑ x : Fin n → ι, (K.submatrix x x).det) =
      (n.factorial : R) * ∑ S ∈ Finset.univ.powersetCard n, principalMinor K S := by
  classical
  let M (x : Fin n → ι) := (K.submatrix x x).det
  let U := Finset.univ.filter (fun x : Fin n → ι => Function.Injective x)
  have hZero (x : Fin n → ι) (h : ¬ Function.Injective x) : M x = 0 := by
    unfold Function.Injective at h
    push_neg at h
    obtain ⟨i, j, he, hne⟩ := h
    apply Matrix.det_zero_of_row_eq hne
    funext c
    change K (x i) (x c) = K (x j) (x c)
    rw [he]
  have hU : (∑ x : Fin n → ι, M x) = ∑ x ∈ U, M x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x _ hx
    exact hZero x (by simpa [U] using hx)
  let E : {x : Fin n → ι // Function.Injective x} ≃ (Fin n ↪ ι) :=
    ⟨fun x => ⟨x.val, x.property⟩, fun x => ⟨x, x.injective⟩, fun _ => rfl, fun _ => rfl⟩
  have hS : (∑ x ∈ U, M x) = ∑ x : Fin n ↪ ι, M x := by
    rw [Finset.sum_subtype (p := fun x : Fin n → ι => Function.Injective x) U (fun x => by simp [U])]
    exact Fintype.sum_equiv E _ _ (fun _ => rfl)
  have hP (S : {S : Finset ι // S.card = n}) (σ : Equiv.Perm (Fin n)) :
      M (embeddingFromImage S σ) = principalMinor K S.val := by
    let e := σ.trans (S.val.orderIsoOfFin S.property).toEquiv
    let B : Matrix S.val S.val R := K.submatrix Subtype.val Subtype.val
    exact Matrix.det_submatrix_equiv_self e B
  change (∑ x : Fin n → ι, M x) = _
  rw [hU, hS, ← Fintype.sum_equiv (embeddingImagePermutationEquiv ι n)
    (fun p => M (embeddingFromImage p.1 p.2)) (fun x : Fin n ↪ ι => M x) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [hP, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_subtype (p := fun S : Finset ι => S.card = n) (Finset.univ.powersetCard n)
    (fun S => by simp)]

/-- The finite determinant of a gap in the form of a finite Fredholm series. -/
theorem det_one_sub_eq_tupleFredholm {ι : Type*}
    [Fintype ι] [LinearOrder ι] (K : Matrix ι ι ℝ) :
    (1 - K).det =
      ∑ n ∈ Finset.range (Fintype.card ι + 1), (-1 : ℝ)^n *
        ((∑ x : Fin n → ι, (K.submatrix x x).det) / (n.factorial : ℝ)) := by
  classical
  rw [det_one_sub_eq_sum_principalMinors]
  rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ]
  apply Finset.sum_congr rfl
  intro n _
  rw [sum_tupleDet_eq_factorial_mul_principalMinors,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

end

end SixVertexJams
