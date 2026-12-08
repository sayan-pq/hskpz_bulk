import AggarwalHuang.ExtendedHermiteKernel
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Finite determinant identity for a spectral projection and transitions

The strictly time-increasing transition matrix is nilpotent, so its
weighted resolvent is a finite sum. The determinant of the extended
kernel with multiplication by a weight reduces to the determinant on
the initial polynomial degrees.
-/

namespace AggarwalHuang

open Matrix Set

noncomputable section

private theorem inverse_one_sub_nilpotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {N : ℕ} (hA : A^N=0) :
    (1-A)*(∑ j ∈ Finset.range N, A^j) = 1 := by
  have h := mul_neg_geom_sum A N
  simpa [hA] using h

/-- Algebraic Eynard–Mehta identity. The matrices can be obtained
from any finite set of observation sites and its quadrature weights. -/
theorem det_eynardMehta_of_nilpotent {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : Matrix ι κ ℝ) (V : Matrix κ ι ℝ)
    (P W : Matrix ι ι ℝ) (N : ℕ) (hNil : (W*P)^N = 0) (hDet : (1-W*P).det = 1) :
    (1+W*(U*V-P)).det =
      (1+V*(∑ j ∈ Finset.range N, (W*P)^j)*W*U).det := by
  let A := W*P
  let S := ∑ j ∈ Finset.range N, A^j
  have hS : (1-A)*S=1 := inverse_one_sub_nilpotent hNil
  have hDetA : (1-A).det = 1 := hDet
  have hFactor : 1+W*(U*V-P) = (1-A)*(1+S*W*U*V) := by
    calc
      _ = (1-A) + W*U*V := by
        rw [Matrix.mul_sub,Matrix.mul_assoc]
        dsimp only [A]
        abel
      _ = (1-A)*(1+S*W*U*V) := by
        rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
          ← Matrix.mul_assoc,hS,Matrix.one_mul]
  rw [hFactor,det_mul,hDetA,one_mul]
  rw [det_one_add_mul_comm]
  simp only [Matrix.mul_assoc,S,A]


private theorem pow_timeOrderedMatrix_apply_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (clock : ι → ℕ) (A : Matrix ι ι ℝ)
    (hA : ∀ i j, clock j ≤ clock i → A i j = 0) :
    ∀ (k : ℕ) (i j : ι), clock j < clock i+k → (A^k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero,one_apply_ne]
    intro he
    subst j
    omega
  | succ k ih =>
    intro i j hij
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : clock j ≤ clock l
    · rw [hA l j h,mul_zero]
    · rw [ih i l (by omega),zero_mul]

private theorem det_one_sub_timeOrderedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (clock : ι → Fin m) (A : Matrix ι ι ℝ)
    (hA : ∀ i j, clock j ≤ clock i → A i j = 0) :
    (1-A).det = 1 := by
  have hBlock : (1-A).BlockTriangular clock := by
    intro i j hij
    have hNe : i ≠ j := fun h => hij.ne (congrArg clock h.symm)
    simp only [Matrix.sub_apply,one_apply_ne hNe,hA i j hij.le,sub_zero]
  rw [hBlock.det_fintype]
  have he (k : Fin m) : ((1-A).toSquareBlock clock k) = 1 := by
    ext i j
    have hClock : clock j.val ≤ clock i.val := by rw [i.property,j.property]
    have h := hA i.val j.val hClock
    simp only [toSquareBlock_def, Matrix.toBlock_apply, Matrix.of_apply, Matrix.sub_apply,h,sub_zero,Matrix.one_apply,
      Subtype.coe_inj]
  simp [he]

/-- Eynard–Mehta at finitely many times with arbitrary quadrature
weights on the sites at those times. -/
theorem det_eynardMehta_timeOrdered {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {m : ℕ} (clock : ι → Fin m)
    (U : Matrix ι κ ℝ) (V : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (w : ι → ℝ)
    (hP : ∀ i j, clock j ≤ clock i → P i j = 0) :
    (1+diagonal w*(U*V-P)).det =
      (1+V*(∑ j ∈ Finset.range m, (diagonal w*P)^j)*diagonal w*U).det := by
  let A := diagonal w*P
  have hA (i j : ι) (hij : clock j ≤ clock i) : A i j = 0 := by
    simp only [A,Matrix.diagonal_mul,hP i j hij,mul_zero]
  have hPow : A^m = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    exact pow_timeOrderedMatrix_apply_eq_zero (fun i => (clock i).val) A hA m i j (by
      change (clock j).val < (clock i).val+m
      have hJ := (clock j).isLt
      omega)
  exact det_eynardMehta_of_nilpotent U V P (diagonal w) m hPow
    (det_one_sub_timeOrderedMatrix clock A hA)

end

end AggarwalHuang
