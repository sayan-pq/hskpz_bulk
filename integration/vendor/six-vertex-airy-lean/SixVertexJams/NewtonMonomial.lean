import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-!
# Monomial evaluation in a Newton basis

The evaluation matrix stays triangular when nodes collide. Multiplication
by the argument acts on Newton coefficients by a lower bidiagonal recurrence.
-/

namespace SixVertexJams.Newton

open Matrix Finset
open scoped BigOperators Topology

noncomputable section

/-- Extend the finite vector of nodes to a natural index. -/
def paddedNode {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then x ⟨j, h⟩ else 0

/-- The monic Newton basis polynomial of degree (i), evaluated at (s). -/
def basisValue {n : ℕ} (x : Fin n → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  ∏ j ∈ range i, (s - paddedNode x j)

/-- Newton coefficients of a monomial, determined without dividing by differences. -/
def monomialCoeff {n : ℕ} (x : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, i => if i.val = 0 then 1 else 0
  | d + 1, i => x i * monomialCoeff x d i +
    if _h : 0 < i.val then monomialCoeff x d ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ else 0

theorem continuous_monomialCoeff {n : ℕ} (d : ℕ) (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => monomialCoeff x d i) := by
  induction d generalizing i with
  | zero => exact continuous_const
  | succ d ih =>
    rw [show (fun x : Fin n → ℝ => monomialCoeff x (d + 1) i) =
      (fun x => x i * monomialCoeff x d i +
        if _h : 0 < i.val then monomialCoeff x d ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ else 0) from rfl]
    apply Continuous.add ((continuous_apply i).mul (ih i))
    split_ifs
    · exact ih _
    · exact continuous_const

theorem abs_monomialCoeff_le {n : ℕ} {x : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ j, |x j| ≤ B) (d : ℕ) (i : Fin n) :
    |monomialCoeff x d i| ≤ (B + 1) ^ d := by
  induction d generalizing i with
  | zero =>
    unfold monomialCoeff
    split_ifs <;> norm_num
  | succ d ih =>
    unfold monomialCoeff
    have hP : 0 ≤ (B + 1) ^ d := pow_nonneg (by positivity) _
    have hX : |x i * monomialCoeff x d i| ≤ B * (B + 1) ^ d := by
      rw [abs_mul]
      exact mul_le_mul (hx i) (ih i) (abs_nonneg _) hB
    have hPrev : |if h : 0 < i.val then monomialCoeff x d ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
        else 0| ≤ (B + 1) ^ d := by
      split_ifs
      · exact ih _
      · simpa only [abs_zero] using hP
    calc
      _ ≤ B * (B + 1) ^ d + (B + 1) ^ d := (abs_add_le _ _).trans (add_le_add hX hPrev)
      _ = _ := by rw [pow_succ]; ring

theorem basisValue_zero {n : ℕ} (x : Fin n → ℝ) (s : ℝ) : basisValue x 0 s = 1 := by
  simp [basisValue]

theorem basisValue_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    basisValue x (i.val + 1) s = basisValue x i.val s * (s - x i) := by
  rw [basisValue, prod_range_succ, paddedNode, dif_pos i.isLt]
  rfl

theorem basisValue_eq_zero_at_node {n : ℕ} (x : Fin n → ℝ) (j : Fin n) {i : ℕ} (h : j.val < i) :
    basisValue x i (x j) = 0 := by
  unfold basisValue
  apply prod_eq_zero (mem_range.mpr h)
  rw [paddedNode, dif_pos j.isLt, sub_self]

private theorem sum_prev_mul_basisValue {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (c : Fin n → ℝ) :
    (∑ i : Fin n,
      (if _h : 0 < i.val then c ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ else 0) *
        basisValue x i.val (x j)) =
    ∑ i : Fin n, c i * basisValue x (i.val + 1) (x j) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hZ := basisValue_eq_zero_at_node x j (i := n + 1) j.isLt
    simp [hZ, Fin.castSucc]
    rfl

/-- Evaluation at any node reconstructs the monomial. This also holds for
repeated nodes, since the Newton coefficients were defined by a recurrence. -/
theorem sum_monomialCoeff_mul_basisValue {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (j : Fin n) :
    (∑ i : Fin n, monomialCoeff x d i * basisValue x i.val (x j)) = x j ^ d := by
  induction d with
  | zero =>
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      rw [Fin.sum_univ_succ]
      simp [monomialCoeff, basisValue_zero]
  | succ d ih =>
    simp only [monomialCoeff, add_mul, sum_add_distrib]
    rw [sum_prev_mul_basisValue, ← sum_add_distrib, pow_succ', ← ih, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [basisValue_succ]
    ring

/-- Evaluation of the first (n) Newton basis polynomials at their nodes. -/
def evaluationMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => basisValue x j.val (x i)

theorem monomialCoeff_eq_zero_of_lt {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (i : Fin n)
    (h : d < i.val) : monomialCoeff x d i = 0 := by
  induction d generalizing i with
  | zero => simp [monomialCoeff, h.ne']
  | succ d ih =>
    rw [monomialCoeff, ih i (by omega), mul_zero, zero_add]
    split_ifs with h₀
    · apply ih
      change d < i.val - 1
      omega
    · rfl

theorem monomialCoeff_diag {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (i : Fin n)
    (h : d = i.val) : monomialCoeff x d i = 1 := by
  induction d generalizing i with
  | zero => simp [monomialCoeff, h.symm]
  | succ d ih =>
    rw [monomialCoeff, monomialCoeff_eq_zero_of_lt x d i (by omega), mul_zero, zero_add]
    rw [dif_pos (show 0 < i.val by omega)]
    apply ih
    change d = i.val - 1
    omega

theorem det_evaluationMatrix {n : ℕ} (x : Fin n → ℝ) :
    (evaluationMatrix x).det = (Matrix.vandermonde x).det := by
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => monomialCoeff x j.val i
  have hC : C.det = 1 := by
    rw [Matrix.det_of_upperTriangular (M := C)
      (fun i j hij => monomialCoeff_eq_zero_of_lt x j.val i hij)]
    simp [C, monomialCoeff_diag]
  have hM : evaluationMatrix x * C = Matrix.vandermonde x := by
    ext i j
    change (∑ k, basisValue x k.val (x i) * monomialCoeff x j.val k) = x i ^ j.val
    simp only [mul_comm (basisValue x _ _), sum_monomialCoeff_mul_basisValue]
  rw [← hM, Matrix.det_mul, hC, mul_one]

end

end SixVertexJams.Newton
