import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diagonal bound for a strictly totally positive determinant
-/

namespace SixVertexJams.Dyson

open Matrix Finset
open scoped BigOperators

noncomputable section

/-- Positivity of every minor with both index lists increasing. -/
def HasPositiveMinors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ {k : ℕ} (r c : Fin k → Fin n), StrictMono r → StrictMono c → 0 < (A.submatrix r c).det

theorem entry_pos_of_hasPositiveMinors {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : HasPositiveMinors A) (i j : Fin n) : 0 < A i j := by
  have hi : StrictMono (fun _ : Fin 1 => i) := fun a b hab =>
    (hab.ne (Subsingleton.elim a b)).elim
  have hj : StrictMono (fun _ : Fin 1 => j) := fun a b hab =>
    (hab.ne (Subsingleton.elim a b)).elim
  have h' := h _ _ hi hj
  rw [Matrix.det_fin_one] at h'
  exact h'

/-- The matrix left after eliminating the leading entry. -/
def leadingSchur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i.succ j.succ - (A i.succ 0 * A 0 j.succ) / A 0 0

theorem det_eq_leading_mul_schur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : A 0 0 ≠ 0) : A.det = A 0 0 * (leadingSchur A).det := by
  let v (i : Fin (n + 1)) := if i = 0 then 0 else -(A i 0 / A 0 0)
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => if j = 0 then v i else 0
  let L := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) + E
  have hL : L.det = 1 := by
    have hTri : L.BlockTriangular OrderDual.toDual := by
      intro i j hij
      change i < j at hij
      have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
      simp [L, E, hj, hij.ne]
    rw [Matrix.det_of_lowerTriangular _ hTri]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = 0 <;> simp [L, E, v, hi]
  let G := L * A
  have hG (i j : Fin (n + 1)) : G i j = A i j + v i * A 0 j := by
    unfold G L
    rw [Matrix.add_mul, Matrix.one_mul]
    change A i j + (E * A) i j = _
    congr 1
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [E]
    · intro k _ hk
      simp [E, hk]
    · simp
  have h00 : G 0 0 = A 0 0 := by rw [hG]; simp [v]
  have hS₀ (i : Fin n) : G i.succ 0 = 0 := by
    rw [hG]
    simp only [v, Fin.succ_ne_zero, if_false]
    field_simp [hA]
    ring
  have hS : G.submatrix Fin.succ Fin.succ = leadingSchur A := by
    ext i j
    change G i.succ j.succ = _
    rw [hG]
    simp only [v, Fin.succ_ne_zero, if_false]
    unfold leadingSchur
    change A i.succ j.succ + -(A i.succ 0 / A 0 0) * A 0 j.succ =
      A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
    ring
  have hDet : G.det = A.det := by rw [show G = L * A from rfl, Matrix.det_mul, hL, one_mul]
  rw [← hDet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h00, hS₀, Fin.succAbove_zero, hS]

private theorem strictMono_cons_zero_succ {k n : ℕ} {r : Fin k → Fin n} (h : StrictMono r) :
    StrictMono (Fin.cons (0 : Fin (n + 1)) (fun i => (r i).succ)) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (hij.ne rfl).elim
    | succ j => simp
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (not_lt_of_ge (Fin.zero_le _))
    | succ j => simpa only [Fin.cons_succ, Fin.succ_lt_succ_iff] using (h (Fin.succ_lt_succ_iff.mp hij))

theorem hasPositiveMinors_leadingSchur {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : HasPositiveMinors A) : HasPositiveMinors (leadingSchur A) := by
  intro k r c hr hc
  let r' : Fin (k + 1) → Fin (n + 1) := Fin.cons 0 fun i => (r i).succ
  let c' : Fin (k + 1) → Fin (n + 1) := Fin.cons 0 fun i => (c i).succ
  let B := A.submatrix r' c'
  have hPos : 0 < B.det := hA r' c' (strictMono_cons_zero_succ hr) (strictMono_cons_zero_succ hc)
  have hB : B 0 0 = A 0 0 := by simp [B, r', c']
  have hA₀ : 0 < A 0 0 := entry_pos_of_hasPositiveMinors hA _ _
  have hSub : leadingSchur B = (leadingSchur A).submatrix r c := by
    ext i j
    simp [leadingSchur, B, r', c']
  rw [det_eq_leading_mul_schur B (by rw [hB]; exact hA₀.ne'), hB, hSub] at hPos
  exact (mul_pos_iff_of_pos_left hA₀).mp hPos

/-- A strictly totally positive determinant is no larger than the product of
the diagonal entries. -/
theorem det_le_diag_prod_of_hasPositiveMinors {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasPositiveMinors A) : A.det ≤ ∏ i, A i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := leadingSchur A
    have hS : HasPositiveMinors S := hasPositiveMinors_leadingSchur hA
    have hA₀ := entry_pos_of_hasPositiveMinors hA 0 0
    have hDiag (i : Fin n) : S i i ≤ A i.succ i.succ :=
      sub_le_self _ (div_nonneg (mul_nonneg (entry_pos_of_hasPositiveMinors hA i.succ 0).le
        (entry_pos_of_hasPositiveMinors hA 0 i.succ).le) hA₀.le)
    rw [det_eq_leading_mul_schur A hA₀.ne', Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_left _ hA₀.le
    exact (ih hS).trans (Finset.prod_le_prod₀ (fun i _ => (entry_pos_of_hasPositiveMinors hS i i).le)
      (fun i _ => hDiag i))

end

end SixVertexJams.Dyson
