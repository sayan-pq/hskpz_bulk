module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Cauchy determinants via polynomial interpolation -/

public section

open Finset Matrix Polynomial

namespace HalfSpaceKPZ.Polymer

/-- The rational Cauchy matrix determinant expressed using the two
Vandermonde matrices. The denominator from each row is made explicit. -/
theorem det_cauchy_eq_vandermonde {K : Type*} [Field K] {n : ℕ}
    (x y : Fin (n+1) → K) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (Matrix.of fun i j ↦ (x i-y j)⁻¹).det =
      ((Matrix.vandermonde x).det * ∏ j, ∏ k ∈ univ.erase j, (y j-y k)) /
        ((Matrix.vandermonde y).det * ∏ i, ∏ j, (x i-y j)) := by
  let p (j : Fin (n+1)) : K[X] := ∏ k ∈ univ.erase j, (X-C (y k))
  let P : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of fun i j ↦ (p j).coeff i.val
  let E (z : Fin (n+1) → K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    Matrix.of fun i j ↦ ∏ k ∈ univ.erase j, (z i-y k)
  have hdeg (j : Fin (n+1)) : (p j).natDegree < n+1 := by
    have h := natDegree_prod_le (univ.erase j) (fun k ↦ (X-C (y k)))
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at h
    exact Nat.lt_succ_of_le (le_trans h (by omega))
  have hEval (z : Fin (n+1) → K) : Matrix.vandermonde z * P = E z := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.vandermonde,P,E,Matrix.of_apply]
    have h := (p j).eval_eq_sum_range' (hdeg j) (z i)
    rw [← Fin.sum_univ_eq_sum_range] at h
    simp only [p,eval_prod,eval_sub,eval_X,eval_C] at h
    rw [h]
    apply sum_congr rfl
    intro k _
    exact mul_comm _ _
  let Y (j : Fin (n+1)) := ∏ k ∈ univ.erase j, (y j-y k)
  have hY : E y = Matrix.diagonal Y := by
    ext i j
    by_cases h : i = j
    · subst i
      simp [E,Y]
    · simp only [E,Matrix.of_apply,Matrix.diagonal_apply_ne _ h]
      exact Finset.prod_eq_zero (mem_erase.mpr ⟨h,mem_univ i⟩) (sub_self _)
  have hyDet : (Matrix.vandermonde y).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hy
  have hCoeff : P.det = (∏ j, Y j)/(Matrix.vandermonde y).det := by
    have h := congrArg Matrix.det (hEval y)
    rw [Matrix.det_mul,hY,Matrix.det_diagonal] at h
    exact (eq_div_iff hyDet).mpr (by rw [mul_comm]; exact h)
  let Q (i : Fin (n+1)) := ∏ j, (x i-y j)
  have hQ : (∏ i, Q i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hxy i j)
  have hScaled : (Matrix.of fun i j ↦ Q i * (x i-y j)⁻¹) = E x := by
    ext i j
    simp only [Matrix.of_apply,E,Q]
    rw [← mul_prod_erase _ _ (mem_univ j)]
    rw [mul_assoc,mul_comm (∏ k ∈ univ.erase j, _),← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr (hxy i j)),one_mul]
  have hDet : (∏ i, Q i)*(Matrix.of fun i j ↦ (x i-y j)⁻¹).det = (Matrix.vandermonde x).det*P.det := by
    rw [← Matrix.det_mul]
    have h := Matrix.det_mul_column Q (Matrix.of fun i j ↦ (x i-y j)⁻¹)
    simp only [Matrix.of_apply] at h
    rw [← h,hScaled,hEval]
  change _ = ((Matrix.vandermonde x).det * ∏ j, Y j) /
    ((Matrix.vandermonde y).det * ∏ i, Q i)
  rw [hCoeff] at hDet
  apply (eq_div_iff (mul_ne_zero hyDet hQ)).mpr
  calc
    _ = ((∏ i, Q i)*(Matrix.of fun i j ↦ (x i-y j)⁻¹).det)*(Matrix.vandermonde y).det := by ac_rfl
    _ = _ := by rw [hDet,mul_assoc,div_mul_cancel₀ _ hyDet]

/-- The sine difference, multiplied by its symmetric exponential factor. -/
theorem complex_sin_mul_exponential (x y : ℂ) :
    Complex.sin ((Real.pi:ℂ)*(x-y)) * (2*Complex.I*Complex.exp ((Real.pi:ℂ)*(x+y)*Complex.I)) =
      Complex.exp (2*(Real.pi:ℂ)*x*Complex.I)-Complex.exp (2*(Real.pi:ℂ)*y*Complex.I) := by
  unfold Complex.sin
  let u := -((Real.pi:ℂ)*(x-y))*Complex.I
  let v := (Real.pi:ℂ)*(x-y)*Complex.I
  let w := (Real.pi:ℂ)*(x+y)*Complex.I
  change (Complex.exp u-Complex.exp v)*Complex.I/2*(2*Complex.I*Complex.exp w) = _
  calc
    _ = (Complex.exp u-Complex.exp v)*Complex.I^2*Complex.exp w := by ring
    _ = (Complex.exp v-Complex.exp u)*Complex.exp w := by rw [Complex.I_sq]; ring
    _ = _ := by
      rw [sub_mul,← Complex.exp_add,← Complex.exp_add]
      simp only [u,v,w]
      congr 2 <;> ring

end HalfSpaceKPZ.Polymer
