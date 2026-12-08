import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# The finite Fredholm series
-/

namespace SixVertexJams

noncomputable section

open scoped BigOperators

/-- The determinant of a principal submatrix. -/
def principalMinor {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (K : Matrix ι ι R) (S : Finset ι) : R :=
  (K.submatrix (fun i : S => i.val) (fun i : S => i.val)).det

private theorem det_mixed_rows {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (K : Matrix ι ι R) (S : Finset ι) :
    (Matrix.of (fun i j => if i ∈ S then -K i j else (1 : Matrix ι ι R) i j)).det =
      (-1 : R) ^ S.card * principalMinor K S := by
  classical
  let P : Matrix ι ι R := Matrix.of fun i j => if i ∈ S then -K i j else (1 : Matrix ι ι R) i j
  let e := Equiv.Set.sumCompl (S : Set ι)
  let A : Matrix S S R := K.submatrix (fun i : S => i.val) (fun i : S => i.val)
  let B : Matrix S ((S : Set ι)ᶜ : Set ι) R :=
    Matrix.of fun i j => -K i.val j.val
  have hP : P.submatrix e e = Matrix.fromBlocks (-A) B 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change (if i.val ∈ S then -K i.val j.val else (1 : Matrix ι ι R) i.val j.val) = -K i.val j.val
      rw [if_pos (show i.val ∈ S from i.property)]
    · change (if i.val ∈ S then -K i.val j.val else (1 : Matrix ι ι R) i.val j.val) = -K i.val j.val
      rw [if_pos (show i.val ∈ S from i.property)]
    · have hij : i.val ≠ j.val := by
        intro h
        exact i.property (h ▸ j.property)
      change (if i.val ∈ S then -K i.val j.val else (1 : Matrix ι ι R) i.val j.val) = 0
      rw [if_neg (show i.val ∉ S from i.property), Matrix.one_apply_ne hij]
    · change (if i.val ∈ S then -K i.val j.val else (1 : Matrix ι ι R) i.val j.val) =
        (1 : Matrix ((S : Set ι)ᶜ : Set ι) ((S : Set ι)ᶜ : Set ι) R) i j
      simp only [show i.val ∉ S from i.property, if_false, Matrix.one_apply, Subtype.ext_iff]
  change P.det = (-1 : R) ^ S.card * A.det
  rw [← Matrix.det_submatrix_equiv_self e P, hP, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, Matrix.det_neg, Fintype.card_coe]

/-- The determinant of `1−K` is the alternating sum of its principal
minors over all subsets of the finite lattice. -/
theorem det_one_sub_eq_sum_principalMinors {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (K : Matrix ι ι R) :
    (1 - K).det = ∑ S : Finset ι, (-1 : R) ^ S.card * principalMinor K S := by
  let D := (Matrix.detRowAlternating : AlternatingMap R (ι → R) R ι)
  have h := D.toMultilinearMap.map_add_univ (-K) (1 : Matrix ι ι R)
  change (-K + 1).det = ∑ S : Finset ι,
    D (S.piecewise (-K) (1 : Matrix ι ι R)) at h
  rw [sub_eq_neg_add, h]
  apply Finset.sum_congr rfl
  intro S _
  have hS : S.piecewise (-K) (1 : Matrix ι ι R) =
      Matrix.of (fun i j => if i ∈ S then -K i j else (1 : Matrix ι ι R) i j) := by
    ext i j
    by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]
  rw [hS]
  exact det_mixed_rows K S

end

end SixVertexJams
