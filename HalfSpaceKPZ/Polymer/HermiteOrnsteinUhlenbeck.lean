module

public import HalfSpaceKPZ.Polymer.HermiteGaussianOrthogonality
public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckVandermonde

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The scalar OU eigenrelation for the Hermite polynomials -/

noncomputable section

public section

open MeasureTheory Polynomial Real

namespace HalfSpaceKPZ.Polymer

private theorem hermitePolynomial_zero : hermitePolynomial 0 = 1 := by simp [hermitePolynomial]

private theorem hermitePolynomial_one : hermitePolynomial 1 = X := by
  simp [hermitePolynomial]

private theorem hermitePolynomial_succ (n : ℕ) :
    hermitePolynomial (n+1) = X * hermitePolynomial n - (hermitePolynomial n).derivative := by
  simp [hermitePolynomial, Polynomial.derivative_map]

private theorem derivative_hermitePolynomial_succ (n : ℕ) :
    (hermitePolynomial (n+1)).derivative = C (((n+1:ℕ):ℝ)) * hermitePolynomial n := by
  induction n with
  | zero => simp [hermitePolynomial_zero, hermitePolynomial_one]
  | succ n ih =>
    rw [hermitePolynomial_succ (n+1), map_sub, derivative_mul, derivative_X, one_mul,
      ih, derivative_C_mul, add_sub_assoc]
    rw [show X*(C (((n+1:ℕ):ℝ))*hermitePolynomial n) -
        C (((n+1:ℕ):ℝ))*(hermitePolynomial n).derivative =
        C (((n+1:ℕ):ℝ)) * hermitePolynomial (n+1) by rw [hermitePolynomial_succ n]; ring,
      ← one_add_mul, ← C_1, ← map_add]
    congr 2
    push_cast
    ring

private theorem integrable_ornsteinUhlenbeckKernel_mul_polynomial {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (x : ℝ) (p : ℝ[X]) :
    Integrable (fun z ↦ ornsteinUhlenbeckKernel r x z * p.eval z) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  convert (integrable_ornsteinUhlenbeckKernel_mul_pow hr hr' x i).const_mul (p.coeff i) using 1
  funext z
  ring

private theorem integral_ornsteinUhlenbeckKernel {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℝ) :
    (∫ z, ornsteinUhlenbeckKernel r x z) = 1 := by
  have hv : 0 < 1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by positivity)]
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-(r*x))).integral_comp
    (MeasurableEquiv.addRight (-(r*x))).measurableEmbedding (heatKernel (1-r^2).toNNReal)
  simpa only [ornsteinUhlenbeckKernel, ← sub_eq_add_neg] using
    h.trans (integral_heatKernel (Real.toNNReal_pos.mpr hv).ne')

private theorem hasDerivAt_ornsteinUhlenbeckKernel {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x y : ℝ) :
    HasDerivAt (ornsteinUhlenbeckKernel r x)
      (-(y-r*x)/(1-r^2) * ornsteinUhlenbeckKernel r x y) y := by
  have hv : 0 < 1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by positivity)]
  have hF : ornsteinUhlenbeckKernel r x = fun y ↦
      (√(2*Real.pi*(1-r^2)))⁻¹ * exp (-(y-r*x)^2/(2*(1-r^2))) := by
    funext z
    simp only [ornsteinUhlenbeckKernel, heatKernel_apply, Real.coe_toNNReal _ hv.le]
  rw [hF]
  have h :=
    ((((hasDerivAt_id y).sub_const (r*x)).pow 2).neg.div_const (2*(1-r^2))).exp
      |>.const_mul (√(2*Real.pi*(1-r^2)))⁻¹
  convert h using 1
  · funext z
    rfl
  · let c := (√(2*Real.pi*(1-r^2)))⁻¹
    let g := exp (-(y-r*x)^2/(2*(1-r^2)))
    change -(y-r*x)/(1-r^2)*(c*g) = c*(g*(-((2:ℝ)*(y-r*x)^1*1)/(2*(1-r^2))))
    simp only [pow_one, mul_one]
    field_simp

private theorem ornsteinUhlenbeckKernel_polynomial_ibp {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x : ℝ) (p : ℝ[X]) :
    (∫ z, ornsteinUhlenbeckKernel r x z * z * p.eval z) =
      r*x * (∫ z, ornsteinUhlenbeckKernel r x z * p.eval z) +
        (1-r^2) * (∫ z, ornsteinUhlenbeckKernel r x z * p.derivative.eval z) := by
  let K := ornsteinUhlenbeckKernel r x
  let v := 1-r^2
  have hv : 0 < v := by dsimp [v]; nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by positivity)]
  have hI (q : ℝ[X]) : Integrable (fun z ↦ K z * q.eval z) :=
    integrable_ornsteinUhlenbeckKernel_mul_polynomial hr hr' x q
  have hS (z : ℝ) : p.eval z * (-(z-r*x)/v*K z) =
      (-v⁻¹)*(K z * ((X - C (r*x))*p).eval z) := by simp; ring
  have h₁ : Integrable (fun z ↦ p.eval z * (-(z-r*x)/v*K z)) := by
    simp_rw [hS]
    exact (hI _).const_mul _
  have hm (q : ℝ[X]) : Integrable (fun z ↦ q.eval z * K z) := by simpa only [mul_comm] using hI q
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun z _ ↦ p.hasDerivAt z) (fun z _ ↦ hasDerivAt_ornsteinUhlenbeckKernel hr hr' x z)
    h₁ (hm p.derivative) (hm p)
  change (∫ z, p.eval z * (-(z-r*x)/v*K z)) = -(∫ z, p.derivative.eval z * K z) at h
  simp_rw [hS, integral_const_mul, mul_comm (p.derivative.eval _)] at h
  have hc : (∫ z, K z * ((X - C (r*x))*p).eval z) = v * ∫ z, K z * p.derivative.eval z := by
    have ht := congrArg (v * ·) h
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hv.ne', neg_one_mul, mul_neg] at ht
    exact neg_inj.mp ht
  have hEq (z : ℝ) : K z * ((X - C (r*x))*p).eval z =
      K z * z * p.eval z - r*x * (K z * p.eval z) := by simp; ring
  have hX : Integrable (fun z ↦ K z * z * p.eval z) := by
    convert hI (X*p) using 1
    funext z
    rw [eval_mul, eval_X, mul_assoc]
  simp_rw [hEq, integral_sub hX ((hI p).const_mul _), integral_const_mul] at hc
  rw [add_comm]
  exact eq_add_of_sub_eq hc

/-- The scalar OU transform multiplies the degree-`n` probabilists'
Hermite polynomial by the eigenvalue `r^n`. -/
theorem integral_ornsteinUhlenbeckKernel_mul_hermitePolynomial {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (n : ℕ) (x : ℝ) :
    (∫ z, ornsteinUhlenbeckKernel r x z * (hermitePolynomial n).eval z) =
      r^n * (hermitePolynomial n).eval x := by
  let K := ornsteinUhlenbeckKernel r x
  have hI (p : ℝ[X]) : Integrable (fun z ↦ K z * p.eval z) :=
    integrable_ornsteinUhlenbeckKernel_mul_polynomial hr hr' x p
  change (∫ z, K z * (hermitePolynomial n).eval z) = _
  induction n using Nat.twoStepInduction with
  | zero => simp [hermitePolynomial_zero, K, integral_ornsteinUhlenbeckKernel hr hr']
  | one =>
    simpa [hermitePolynomial_one, mul_assoc, K, integral_ornsteinUhlenbeckKernel hr hr'] using
      ornsteinUhlenbeckKernel_polynomial_ibp hr hr' x (1 : ℝ[X])
  | more n hn hn1 =>
    let p := hermitePolynomial (n+1)
    have hX : Integrable (fun z ↦ K z * z * p.eval z) := by
      convert hI (X*p) using 1
      funext z
      rw [eval_mul, eval_X, mul_assoc]
    have hP : (∫ z, K z * p.derivative.eval z) =
        (((n+1:ℕ):ℝ)) * (r^n * (hermitePolynomial n).eval x) := by
      unfold p
      rw [derivative_hermitePolynomial_succ]
      simp_rw [eval_mul, eval_C, show ∀ z : ℝ, K z * (↑(n+1:ℕ) * (hermitePolynomial n).eval z) =
        (↑(n+1:ℕ):ℝ) * (K z * (hermitePolynomial n).eval z) from fun z ↦ by ring, integral_const_mul, hn]
    calc
      _ = (∫ z, K z * z * p.eval z) - ∫ z, K z * p.derivative.eval z := by
        rw [hermitePolynomial_succ (n+1), ← integral_sub hX (hI p.derivative)]
        apply integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp [p]
        ring
      _ = _ := by
        rw [ornsteinUhlenbeckKernel_polynomial_ibp hr hr' x p, hP, show (∫ z, K z * p.eval z) =
          r^(n+1) * p.eval x from hn1]
        rw [hermitePolynomial_succ (n+1), derivative_hermitePolynomial_succ n]
        simp only [p, eval_sub, eval_mul, eval_X, eval_C, pow_succ]
        ring

private theorem symmetricMehlerKernel_mul_gaussianHermiteFunction (n : ℕ) (h x y : ℝ) :
    symmetricMehlerKernel h x y * gaussianHermiteFunction n y =
      (√(heatKernel 1 x) / √(n.factorial:ℝ)) *
        (ornsteinUhlenbeckKernel (exp (-h)) x y * (hermitePolynomial n).eval y) := by
  have hy : 0 < √(heatKernel 1 y) := sqrt_pos.mpr (heatKernel_pos one_ne_zero _)
  rw [symmetricMehlerKernel, sqrt_div (heatKernel_nonneg 1 x), gaussianHermiteFunction]
  field_simp

/-- The normalized Hermite function has eigenvalue `exp (-(n*h))` under
the symmetric Mehler transition. -/
theorem integral_symmetricMehlerKernel_mul_gaussianHermiteFunction (n : ℕ)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (∫ y, symmetricMehlerKernel h x y * gaussianHermiteFunction n y) =
      exp (-(n*h)) * gaussianHermiteFunction n x := by
  simp_rw [symmetricMehlerKernel_mul_gaussianHermiteFunction, integral_const_mul]
  rw [integral_ornsteinUhlenbeckKernel_mul_hermitePolynomial (exp_pos _)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)), ← exp_natCast_mul, gaussianHermiteFunction]
  simp only [mul_neg]
  ring

end HalfSpaceKPZ.Polymer
