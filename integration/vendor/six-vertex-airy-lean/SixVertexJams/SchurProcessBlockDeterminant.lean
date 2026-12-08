import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Algebraic block determinant for a Schur process

The determinant of the marked path partition function factors as the
original partition function times the determinant of the extended kernel.
The strictly time-ordered propagation term is subtracted from the
finite-rank term.
-/

namespace SixVertexJams.SchurProcess

open Matrix

variable {𝕜 I X : Type*} [Field 𝕜] [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem det_observation_resolvent
    (A : Matrix I I 𝕜) (L : Matrix I X 𝕜) (R : Matrix X I 𝕜)
    (Q D : Matrix X X 𝕜) (hA : IsUnit A.det) (hQ : (1 - Q * D).det = 1) :
    (A + L * D * (1 - Q * D)⁻¹ * R).det =
      A.det * (1 + (R * A⁻¹ * L - Q) * D).det := by
  let M : Matrix X X 𝕜 := 1 - Q * D
  have hM : M.det = 1 := hQ
  have hMu : IsUnit M.det := hM ▸ isUnit_one
  have hAlong : A + L * D * M⁻¹ * R = A + (L * D) * (M⁻¹ * R) := by
    rw [Matrix.mul_assoc (L * D)]
  change (A + L * D * M⁻¹ * R).det = _
  rw [hAlong, Matrix.det_add_mul _ _ hA]
  congr 1
  let H : Matrix X X 𝕜 := R * A⁻¹ * L * D
  have hH : (M⁻¹ * R) * A⁻¹ * (L * D) = M⁻¹ * H := by
    simp only [H, Matrix.mul_assoc]
  rw [hH]
  have hEq : M * (1 + M⁻¹ * H) = 1 + (R * A⁻¹ * L - Q) * D := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hMu]
    change 1 - Q * D + R * A⁻¹ * L * D = _
    rw [Matrix.sub_mul]
    abel
  rw [← hEq, Matrix.det_mul, hM, one_mul]

/-- A strictly upper triangular block matrix remains determinant one after
adding its negative to the identity. -/
theorem det_one_sub_of_strictly_forward {T : Type*} [LinearOrder T]
    (time : X → T) (U : Matrix X X 𝕜) (hU : ∀ i j, time j ≤ time i → U i j = 0) :
    (1 - U).det = 1 := by
  classical
  have hTri : (1 - U).BlockTriangular time := by
    intro i j h
    have hne : i ≠ j := fun e => (by simpa [e] using h : False)
    simp [Matrix.one_apply_ne hne, hU i j h.le]
  rw [hTri.det]
  apply Finset.prod_eq_one
  intro t _
  have hblock : (1 - U).toSquareBlock time t = 1 := by
    ext i j
    have he : time i.1 = time j.1 := i.2.trans j.2.symm
    rw [Matrix.toSquareBlock_def]
    by_cases hij : i = j
    · subst hij
      simp [hU]
    · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hv, hU i j he.ge]
  rw [hblock, Matrix.det_one]

end SixVertexJams.SchurProcess
