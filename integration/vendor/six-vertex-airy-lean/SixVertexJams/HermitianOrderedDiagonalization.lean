import Mathlib.LinearAlgebra.UnitaryGroup
import SixVertexJams.HermitianRadialSpectrum
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Ordered unitary diagonalization

A permutation matrix acts on the diagonal by reindexing its entries.
Composing the spectral basis with this unitary puts the diagonal
in increasing order, with multiplicities retained.
-/

namespace SixVertexJams.Dyson

open Matrix

noncomputable section

/-- The unitary matrix that permutes coordinate vectors. -/
def permutationUnitary {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) :
    Matrix.unitaryGroup ι ℂ := by
  refine ⟨σ.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, PEquiv.toMatrix_toPEquiv_apply,
    Matrix.one_apply]
  simp [Pi.single_apply, eq_comm]

/-- Conjugating a diagonal matrix by a permutation unitary permutes its diagonal. -/
theorem permutationUnitary_conjugate_diagonal {ι : Type*} [DecidableEq ι] [Fintype ι]
    (σ : Equiv.Perm ι) (x : ι → ℂ) :
    (permutationUnitary σ : Matrix ι ι ℂ) * Matrix.diagonal x *
        star (permutationUnitary σ : Matrix ι ι ℂ) = Matrix.diagonal (x ∘ σ) := by
  change σ.permMatrix ℂ * Matrix.diagonal x * star (σ.permMatrix ℂ) = _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.Perm.inv_def, σ.injective.eq_iff]

/-- Every Hermitian matrix is unitarily conjugate to the diagonal
of its increasingly ordered real eigenvalues. -/
theorem exists_unitary_diagonalize_increasing {n : ℕ} (A : HermitianMatrix (Fin n)) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      A.val = (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i => (finiteIncreasingEigenvalues A i : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let σ : Equiv.Perm (Fin n) := e.symm.trans (Fin.revPerm.trans c)
  let x : Fin n → ℂ := fun i => (finiteIncreasingEigenvalues A i : ℂ)
  have hx : x ∘ σ = fun i => (A.property.eigenvalues i : ℂ) := by
    funext i
    simp only [Function.comp_apply, x, σ, finiteIncreasingEigenvalues, increasingEigenvalues,
      Equiv.trans_apply, ← show c = finCongr (Fintype.card_fin n) from rfl,
      Equiv.symm_apply_apply, Fin.revPerm_apply, Fin.rev_rev]
    rfl
  let V := A.property.eigenvectorUnitary
  let W := permutationUnitary σ
  refine ⟨V * W, ?_⟩
  change A.val = ((V : Matrix (Fin n) (Fin n) ℂ) * W) * Matrix.diagonal x *
    star ((V : Matrix (Fin n) (Fin n) ℂ) * W)
  calc
    A.val = (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (x ∘ σ) * star
        (V : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hx]
      exact A.property.spectral_theorem
    _ = _ := by
      rw [← permutationUnitary_conjugate_diagonal, star_mul]
      simp only [W, Matrix.mul_assoc]

end

end SixVertexJams.Dyson
