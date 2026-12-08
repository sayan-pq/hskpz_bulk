import Mathlib.RingTheory.Polynomial.Hermite.Basic
import SixVertexJams.GaussianPolynomialMoments
import SixVertexJams.DeterminantIntegral
import SixVertexJams.DysonZeroBridgeDensity
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Hermite polynomials for the finite Dyson ensemble

The normalization here is probabilists' Hermite polynomials against
the standard Gaussian measure. The determinant of their evaluations
is the Vandermonde determinant, as the polynomials are monic.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Polynomial Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson

noncomputable section

def realHermite (n : ℕ) : Polynomial ℝ := (hermite n).map (Int.castRingHom ℝ)

/-- Hermite polynomials normalized in real Gaussian (L^2). -/
def gaussianHermite (n : ℕ) (x : ℝ) : ℝ := (realHermite n).eval x / Real.sqrt (n.factorial : ℝ)

theorem realHermite_monic (n : ℕ) : (realHermite n).Monic :=
  (hermite_monic n).map _

theorem realHermite_natDegree (n : ℕ) : (realHermite n).natDegree = n := by
  rw [realHermite,(hermite_monic n).natDegree_map _ ,natDegree_hermite]

theorem realHermite_succ (n : ℕ) :
    realHermite (n+1) = X*realHermite n - derivative (realHermite n) := by
  simp [realHermite,hermite_succ,derivative_map]

theorem integrable_eval_gaussian (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n c =>
    simpa only [eval_monomial] using (integrable_pow_gaussianReal_zero_one n).const_mul c

theorem integral_mul_eval_eq_derivative (p : Polynomial ℝ) :
    (∫ x, x*p.eval x ∂gaussianReal 0 1) = ∫ x, p.derivative.eval x ∂gaussianReal 0 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, mul_add, derivative_add]
    rw [integral_add,integral_add,hp,hq]
    · exact integrable_eval_gaussian _
    · exact integrable_eval_gaussian _
    · convert integrable_eval_gaussian (X*p) using 1
      ext x
      simp [Polynomial.eval_mul]
    · convert integrable_eval_gaussian (X*q) using 1
      ext x
      simp [Polynomial.eval_mul]
  | monomial n c =>
    cases n with
    | zero =>
      simp only [derivative_monomial,Nat.cast_zero,mul_zero,monomial_zero_right,
        eval_zero,integral_zero,eval_monomial,pow_zero,mul_one]
      rw [show (fun x : ℝ => x*c) = (fun x => c*x) by funext x; ring,
        integral_const_mul]
      have hm : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := by
        simpa only [gaussianMoment,pow_one] using gaussianMoment_one
      rw [hm,mul_zero]
    | succ n =>
      simp only [eval_monomial, derivative_monomial_succ, ← mul_left_comm, ← pow_succ']
      simp_rw [integral_const_mul]
      change c*gaussianMoment (n+2) = c*((n:ℝ)+1)*gaussianMoment n
      rw [gaussianMoment_recurrence]
      push_cast
      ring

private theorem integral_eval_mul_realHermite_succ (p : Polynomial ℝ) (n : ℕ) :
    (∫ x, p.eval x*(realHermite (n+1)).eval x ∂gaussianReal 0 1) =
      ∫ x, p.derivative.eval x*(realHermite n).eval x ∂gaussianReal 0 1 := by
  let H := realHermite n
  have h := integral_mul_eval_eq_derivative (p*H)
  simp only [eval_mul,derivative_mul,eval_add] at h
  have hInt (q r : Polynomial ℝ) :
      Integrable (fun x : ℝ => q.eval x * r.eval x) (gaussianReal 0 1) := by
    simpa only [eval_mul] using integrable_eval_gaussian (q*r)
  rw [integral_add (hInt _ _) (hInt _ _)] at h
  simp only [realHermite_succ,eval_sub,eval_mul,eval_X,mul_sub]
  rw [integral_sub _ (hInt _ _)]
  · rw [show (fun x : ℝ => p.eval x * (x * H.eval x)) = fun x => x*(p.eval x*H.eval x) by
      funext x; ring]
    linarith only [h]
  · convert integrable_eval_gaussian (p*(X*H)) using 1
    ext x
    simp [Polynomial.eval_mul,H]

theorem integral_eval_mul_realHermite (p : Polynomial ℝ) (n : ℕ) :
    (∫ x, p.eval x*(realHermite n).eval x ∂gaussianReal 0 1) =
      ∫ x, (derivative^[n] p).eval x ∂gaussianReal 0 1 := by
  induction n generalizing p with
  | zero => simp [realHermite,hermite_zero]
  | succ n ih =>
    rw [integral_eval_mul_realHermite_succ,ih, Function.iterate_succ_apply]

private theorem iterate_derivative_realHermite_self (n : ℕ) :
    derivative^[n] (realHermite n) = C (n.factorial : ℝ) := by
  have hDeg : (derivative^[n] (realHermite n)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by
      simpa only [realHermite_natDegree,tsub_self] using natDegree_iterate_derivative (realHermite n) n)
  have hc : (realHermite n).coeff n = 1 := by
    have h := (realHermite_monic n).leadingCoeff
    rwa [leadingCoeff,realHermite_natDegree] at h
  have he := eq_C_of_natDegree_eq_zero hDeg
  rw [coeff_iterate_derivative,zero_add,Nat.descFactorial_self,hc] at he
  simpa using he

theorem integral_realHermite_mul (m n : ℕ) :
    (∫ x, (realHermite m).eval x*(realHermite n).eval x ∂gaussianReal 0 1) =
      if m = n then (n.factorial : ℝ) else 0 := by
  rcases lt_trichotomy m n with h|rfl|h
  · rw [if_neg h.ne,integral_eval_mul_realHermite]
    rw [iterate_derivative_eq_zero (by simpa only [realHermite_natDegree] using h)]
    simp
  · rw [if_pos rfl,integral_eval_mul_realHermite,iterate_derivative_realHermite_self]
    simp
  · rw [if_neg h.ne',show (fun x : ℝ => (realHermite m).eval x*(realHermite n).eval x) =
      (fun x => (realHermite n).eval x*(realHermite m).eval x) by funext x; ring,
      integral_eval_mul_realHermite]
    rw [iterate_derivative_eq_zero (by simpa only [realHermite_natDegree] using h)]
    simp

theorem integrable_gaussianHermite_mul (m n : ℕ) :
    Integrable (fun x => gaussianHermite m x * gaussianHermite n x) (gaussianReal 0 1) := by
  have h := (integrable_eval_gaussian (realHermite m*realHermite n)).div_const
    (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))
  simpa only [eval_mul,gaussianHermite,div_mul_div_comm] using h

theorem integral_gaussianHermite_mul (m n : ℕ) :
    (∫ x, gaussianHermite m x * gaussianHermite n x ∂gaussianReal 0 1) =
      if m = n then 1 else 0 := by
  simp_rw [gaussianHermite,div_mul_div_comm,integral_div,integral_realHermite_mul]
  split_ifs with h
  · subst m
    have hF : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [← sq,Real.sq_sqrt hF.le,div_self hF.ne']
  · rw [zero_div]


theorem det_realHermite_eval {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => (realHermite i.val).eval (x j))).det =
      (Matrix.vandermonde x).det := by
  have h := (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun i => realHermite i.val) (fun i => realHermite_natDegree i.val)
    (fun i => realHermite_monic i.val)).symm
  rw [← Matrix.det_transpose] at h
  exact h

/-- The square of the Gaussian-normalized Hermite evaluation determinant. -/
theorem det_gaussianHermite_eval_sq {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => gaussianHermite i.val (x j))).det ^ 2 =
      (Matrix.vandermonde x).det ^ 2 * ∏ i : Fin n, (i.val.factorial : ℝ)⁻¹ := by
  let D := diagonal (fun i : Fin n => (Real.sqrt (i.val.factorial : ℝ))⁻¹)
  let V := Matrix.of (fun i j : Fin n => (realHermite i.val).eval (x j))
  have he : Matrix.of (fun i j : Fin n => gaussianHermite i.val (x j)) = D*V := by
    ext i j
    simp only [D,V,Matrix.of_apply,diagonal_mul,gaussianHermite,div_eq_mul_inv,mul_comm]
  rw [he,det_mul,show V.det = (Matrix.vandermonde x).det from det_realHermite_eval x,
    show D.det = ∏ i : Fin n, (Real.sqrt (i.val.factorial : ℝ))⁻¹ from det_diagonal,
    mul_pow,← Finset.prod_pow,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The equal-time Hermite projection kernel, with reference measure
the standard Gaussian. -/
def gaussianHermiteKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k : Fin n, gaussianHermite k.val x*gaussianHermite k.val y

theorem det_gaussianHermiteKernel {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => gaussianHermiteKernel n (x i) (x j))).det =
      (Matrix.vandermonde x).det ^ 2 * ∏ i : Fin n, (i.val.factorial : ℝ)⁻¹ := by
  let V := Matrix.of (fun i j : Fin n => gaussianHermite i.val (x j))
  have he : Matrix.of (fun i j : Fin n => gaussianHermiteKernel n (x i) (x j)) = Vᵀ*V := by
    ext i j
    simp [gaussianHermiteKernel,Matrix.mul_apply,V]
  rw [he,det_mul,det_transpose,← sq]
  exact det_gaussianHermite_eval_sq x

theorem chamberHeatDensity_zero_one_eq_gaussianHermite {n : ℕ} (x : Fin n → ℝ) :
    chamberHeatDensity 1 (fun _ => 0) x =
      (∏ j : Fin n, heatDensity 1 (x j)) *
        (Matrix.of (fun i j : Fin n => gaussianHermiteKernel n (x i) (x j))).det := by
  have hsym (i : Fin n) : heatDensity 1 (-(x i)) = heatDensity 1 (x i) := by
    simp [heatDensity]
  have hKernel : normalizedHeatKernel 1 (fun _ => 0) x = normalizedHeatKernel 1 x (fun _ => 0) := by
    exact normalizedHeatKernel_swap _ _ _
  rw [chamberHeatDensity,hKernel,normalizedHeatKernel_zero_right_eq,det_gaussianHermiteKernel]
  simp_rw [hsym]
  simp [zeroHeatNormalizer,div_eq_mul_inv,mul_assoc,mul_comm]
  ring

end

end AggarwalHuang
