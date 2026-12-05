module

public import HalfSpaceKPZ.Heat.Kernels
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Probabilists' Hermite orthogonality under the standard Gaussian -/

noncomputable section

public section

open MeasureTheory Polynomial Real

namespace HalfSpaceKPZ.Polymer

/-- The real probabilists' Hermite polynomial, with leading coefficient one. -/
@[expose] def hermitePolynomial (n : ℕ) : ℝ[X] :=
  (Polynomial.hermite n).map (Int.castRingHom ℝ)

@[simp] theorem hermitePolynomial_natDegree (n : ℕ) : (hermitePolynomial n).natDegree = n := by
  rw [hermitePolynomial, (Polynomial.hermite_monic n).natDegree_map, Polynomial.natDegree_hermite]

theorem hermitePolynomial_monic (n : ℕ) : (hermitePolynomial n).Monic :=
  (Polynomial.hermite_monic n).map _

private def G (x : ℝ) : ℝ := exp (-(x^2/2))

private theorem integrable_polynomial_mul_gaussian (p : ℝ[X]) :
    Integrable (fun x ↦ p.eval x * G x) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply integrable_finsetSum
  intro i _
  have hi : (-1:ℝ) < i := (by norm_num : (-1:ℝ) < 0).trans_le (Nat.cast_nonneg i)
  have hh := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) hi
  convert hh.const_mul (p.coeff i) using 1
  funext x
  rw [rpow_natCast]
  unfold G
  ring_nf

private theorem eval_hermitePolynomial (n : ℕ) (x : ℝ) :
    (hermitePolynomial n).eval x = aeval x (Polynomial.hermite n) := by
  rw [hermitePolynomial, eval_map]
  rfl

private theorem iterate_deriv_G (n : ℕ) (x : ℝ) :
    deriv^[n] G x = (-1:ℝ)^n * (hermitePolynomial n).eval x * G x := by
  rw [eval_hermitePolynomial]
  exact Polynomial.deriv_gaussian_eq_hermite_mul_gaussian n x

private theorem hasDerivAt_iterate_deriv_G (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv^[n] G) (deriv^[n+1] G x) x := by
  rw [Function.iterate_succ_apply']
  apply DifferentiableAt.hasDerivAt
  simp_rw [show deriv^[n] G = _ from funext (iterate_deriv_G n)]
  apply DifferentiableAt.mul
  · exact DifferentiableAt.const_mul ((hermitePolynomial n).differentiableAt) _
  · unfold G
    fun_prop

private theorem integrable_polynomial_mul_iterate_deriv_G (p : ℝ[X]) (n : ℕ) :
    Integrable (fun x ↦ p.eval x * deriv^[n] G x) := by
  simp_rw [iterate_deriv_G]
  convert (integrable_polynomial_mul_gaussian (p * hermitePolynomial n)).const_mul ((-1:ℝ)^n) using 1
  funext x
  rw [eval_mul]
  ring

private theorem integral_polynomial_mul_iterate_deriv_G (p : ℝ[X]) (n : ℕ) :
    (∫ x, p.eval x * deriv^[n] G x) = (-1:ℝ)^n * ∫ x, (derivative^[n] p).eval x * G x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ p.hasDerivAt x) (fun x _ ↦ hasDerivAt_iterate_deriv_G n x)
      (integrable_polynomial_mul_iterate_deriv_G p (n+1))
      (integrable_polynomial_mul_iterate_deriv_G p.derivative n)
      (integrable_polynomial_mul_iterate_deriv_G p n)
    change (∫ x, p.eval x * deriv^[n+1] G x) = -(∫ x, p.derivative.eval x * deriv^[n] G x) at h
    rw [h, ih, Function.iterate_succ_apply, pow_succ]
    ring

/-- Gaussian integration by parts with the exact monic Hermite normalization. -/
theorem integral_polynomial_mul_hermitePolynomial_gaussian (p : ℝ[X]) (n : ℕ) :
    (∫ x, p.eval x * (hermitePolynomial n).eval x * heatKernel 1 x) =
      ∫ x, (derivative^[n] p).eval x * heatKernel 1 x := by
  have h : (∫ x, p.eval x * (hermitePolynomial n).eval x * G x) =
      ∫ x, (derivative^[n] p).eval x * G x := by
    have hEq (x : ℝ) : p.eval x * deriv^[n] G x =
        (-1:ℝ)^n * (p.eval x * (hermitePolynomial n).eval x * G x) := by
      rw [iterate_deriv_G]
      ring
    have hInt := integral_polynomial_mul_iterate_deriv_G p n
    simp_rw [hEq, integral_const_mul] at hInt
    have hn' : (-1:ℝ)^n ≠ 0 := by positivity
    exact mul_left_cancel₀ hn' hInt
  let C : ℝ := (√(2*Real.pi))⁻¹
  have hG (x : ℝ) : heatKernel 1 x = G x * C := by
    unfold G C
    simp only [heatKernel_apply, NNReal.coe_one, mul_one, neg_div]
    ring
  simp_rw [hG, ← mul_assoc, integral_mul_const]
  exact congrArg (· * C) h

private theorem derivative_iterate_hermitePolynomial_self (n : ℕ) :
    derivative^[n] (hermitePolynomial n) = Polynomial.C (n.factorial : ℝ) := by
  ext m
  rw [coeff_iterate_derivative]
  rcases m with (_ | m)
  · have hc : (hermitePolynomial n).coeff n = 1 := by
      have h : (hermitePolynomial n).coeff (hermitePolynomial n).natDegree = 1 :=
        hermitePolynomial_monic n
      simpa only [hermitePolynomial_natDegree] using h
    simp [hc, Nat.descFactorial_self]
  · have hc : (hermitePolynomial n).coeff (m+1+n) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hermitePolynomial_natDegree]; omega)
    simp [hc]

/-- The exact squared norms are factorials for the standard normal density. -/
theorem integral_hermitePolynomial_mul_hermitePolynomial_gaussian (i j : ℕ) :
    (∫ x, (hermitePolynomial i).eval x * (hermitePolynomial j).eval x * heatKernel 1 x) =
      if i = j then (i.factorial : ℝ) else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hd : derivative^[j] (hermitePolynomial i) = 0 :=
      Polynomial.iterate_derivative_eq_zero ((hermitePolynomial_natDegree i).symm ▸ hij)
    rw [integral_polynomial_mul_hermitePolynomial_gaussian, hd]
    simp [hij.ne]
  · rw [integral_polynomial_mul_hermitePolynomial_gaussian, derivative_iterate_hermitePolynomial_self]
    simp [integral_const_mul, integral_heatKernel one_ne_zero]
  · simp_rw [mul_comm ((hermitePolynomial i).eval _)]
    rw [integral_polynomial_mul_hermitePolynomial_gaussian]
    have hd : derivative^[i] (hermitePolynomial j) = 0 :=
      Polynomial.iterate_derivative_eq_zero ((hermitePolynomial_natDegree j).symm ▸ hji)
    simp [hd, hji.ne']

/-- The normalized Hermite mode in Lebesgue measure, with the Gaussian of variance one. -/
@[expose] def gaussianHermiteFunction (n : ℕ) (x : ℝ) : ℝ :=
  (hermitePolynomial n).eval x * √(heatKernel 1 x) / √(n.factorial : ℝ)

@[fun_prop] theorem continuous_gaussianHermiteFunction (n : ℕ) :
    Continuous (gaussianHermiteFunction n) := by
  unfold gaussianHermiteFunction
  exact ((hermitePolynomial n).continuous.mul
    (Real.continuous_sqrt.comp (continuous_heatKernel 1))).div_const _

private theorem gaussianHermiteFunction_mul (i j : ℕ) (x : ℝ) :
    gaussianHermiteFunction i x * gaussianHermiteFunction j x =
      ((hermitePolynomial i).eval x * (hermitePolynomial j).eval x * heatKernel 1 x) /
        (√(i.factorial : ℝ)*√(j.factorial : ℝ)) := by
  simp only [gaussianHermiteFunction, ← mul_div_mul_comm]
  congr 1
  calc
    _ = (hermitePolynomial i).eval x * (hermitePolynomial j).eval x *
        (√(heatKernel 1 x) * √(heatKernel 1 x)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (heatKernel_nonneg 1 x)]

theorem integrable_gaussianHermiteFunction_mul (i j : ℕ) :
    Integrable (fun x ↦ gaussianHermiteFunction i x * gaussianHermiteFunction j x) := by
  simp_rw [gaussianHermiteFunction_mul]
  have h (x : ℝ) : heatKernel 1 x = (√(2*Real.pi))⁻¹ * G x := by
    simp only [heatKernel_apply, NNReal.coe_one, mul_one, G, neg_div]
  simp_rw [h]
  convert ((integrable_polynomial_mul_gaussian (hermitePolynomial i * hermitePolynomial j)).const_mul
    (√(2*Real.pi))⁻¹).div_const (√(i.factorial : ℝ)*√(j.factorial : ℝ)) using 1
  funext x
  rw [eval_mul]
  ring

theorem integral_gaussianHermiteFunction_mul (i j : ℕ) :
    (∫ x, gaussianHermiteFunction i x * gaussianHermiteFunction j x) =
      if i = j then 1 else 0 := by
  simp_rw [gaussianHermiteFunction_mul]
  rw [integral_div, integral_hermitePolynomial_mul_hermitePolynomial_gaussian]
  split_ifs with h
  · subst j
    rw [Real.mul_self_sqrt (by positivity), div_self (by positivity)]
  · simp

end HalfSpaceKPZ.Polymer
