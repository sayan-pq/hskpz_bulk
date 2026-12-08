import AggarwalHuang.HermiteOrnsteinUhlenbeck
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Complex Gaussian moments of Hermite polynomials
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Polynomial Complex
open SixVertexJams.Brownian

noncomputable section

theorem integrable_eval_complex_gaussian (p : Polynomial ℂ) :
    Integrable (fun x : ℝ => p.eval (x:ℂ)) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n c =>
    have h : Integrable (fun x : ℝ => ((x^n:ℝ):ℂ)) (gaussianReal 0 1) :=
      (integrable_pow_gaussianReal_zero_one n).ofReal
    simpa only [eval_monomial, Complex.ofReal_pow] using h.const_mul c

theorem integral_mul_eval_complex_eq_derivative (p : Polynomial ℂ) :
    (∫ x : ℝ, (x:ℂ)*p.eval (x:ℂ) ∂gaussianReal 0 1) =
      ∫ x : ℝ, p.derivative.eval (x:ℂ) ∂gaussianReal 0 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,mul_add,derivative_add]
    rw [integral_add,integral_add,hp,hq]
    · exact integrable_eval_complex_gaussian _
    · exact integrable_eval_complex_gaussian _
    · convert integrable_eval_complex_gaussian (X*p) using 1
      ext x
      simp [Polynomial.eval_mul]
    · convert integrable_eval_complex_gaussian (X*q) using 1
      ext x
      simp [Polynomial.eval_mul]
  | monomial n c =>
    cases n with
    | zero =>
      simp only [derivative_monomial,Nat.cast_zero,mul_zero,monomial_zero_right,
        eval_zero,integral_zero,eval_monomial,pow_zero,mul_one]
      rw [show (fun x : ℝ => (x:ℂ)*c) = (fun x : ℝ => c*(x:ℂ)) by funext x; ring,
        integral_const_mul,integral_complex_ofReal]
      have hm : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := by
        simpa only [gaussianMoment,pow_one] using gaussianMoment_one
      rw [hm,ofReal_zero,mul_zero]
    | succ n =>
      simp only [eval_monomial,derivative_monomial_succ,← mul_left_comm,← pow_succ']
      simp_rw [integral_const_mul,← Complex.ofReal_pow,integral_complex_ofReal]
      change c*(gaussianMoment (n+2):ℂ) = c*((n:ℂ)+1)*(gaussianMoment n:ℂ)
      rw [gaussianMoment_recurrence]
      push_cast
      ring

theorem integrable_complexGaussianPower (n : ℕ) (x : ℝ) :
    Integrable (fun z : ℝ => ((x:ℂ)+I*(z:ℂ))^n) (gaussianReal 0 1) := by
  let p : Polynomial ℂ := (C (x:ℂ)+C I*X)^n
  convert integrable_eval_complex_gaussian p using 1
  ext z
  simp [p]

private theorem complexGaussianPower_recurrence (n : ℕ) (x : ℝ) :
    (∫ z : ℝ, ((x:ℂ)+I*(z:ℂ))^(n+2) ∂gaussianReal 0 1) =
      (x:ℂ)*(∫ z : ℝ, ((x:ℂ)+I*(z:ℂ))^(n+1) ∂gaussianReal 0 1) -
      ((n:ℂ)+1)*(∫ z : ℝ, ((x:ℂ)+I*(z:ℂ))^n ∂gaussianReal 0 1) := by
  let B : Polynomial ℂ := C (x:ℂ)+C I*X
  have he : derivative B = C I := by simp [B]
  have h := integral_mul_eval_complex_eq_derivative (B^(n+1))
  rw [derivative_pow,he] at h
  simp only [eval_mul,eval_pow,eval_C,add_tsub_cancel_right] at h
  have hB (z : ℝ) : B.eval (z:ℂ) = (x:ℂ)+I*(z:ℂ) := by simp [B]
  simp_rw [hB] at h
  rw [show (fun z : ℝ => ((n+1:ℕ):ℂ)*((x:ℂ)+I*(z:ℂ))^n*I) =
      (fun z : ℝ => (((n:ℂ)+1)*I)*((x:ℂ)+I*(z:ℂ))^n) by push_cast; funext z; ring,
    integral_const_mul] at h
  have hI : Integrable (fun z : ℝ => (z:ℂ)*((x:ℂ)+I*(z:ℂ))^(n+1)) (gaussianReal 0 1) := by
    convert integrable_eval_complex_gaussian (X*B^(n+1)) using 1
    ext z
    simp [Polynomial.eval_mul,B]
  rw [show (fun z : ℝ => ((x:ℂ)+I*(z:ℂ))^(n+2)) =
      (fun z : ℝ => (x:ℂ)*((x:ℂ)+I*(z:ℂ))^(n+1) +
        I*((z:ℂ)*((x:ℂ)+I*(z:ℂ))^(n+1))) by funext z; rw [pow_succ]; ring]
  rw [integral_add ((integrable_complexGaussianPower (n+1) x).const_mul _) (hI.const_mul _),
    integral_const_mul,integral_const_mul,h]
  have hII : I * (((n:ℂ)+1)*I) = -((n:ℂ)+1) := by
    rw [mul_comm ((n:ℂ)+1) I,← mul_assoc,I_mul_I,neg_one_mul]
  rw [← mul_assoc,hII]
  ring

/-- The $n$-th moment of `x + iZ`, with standard real Gaussian `Z`,
equals the probabilists' Hermite polynomial. -/
theorem integral_complexGaussianPower (n : ℕ) (x : ℝ) :
    (∫ z : ℝ, ((x:ℂ)+I*(z:ℂ))^n ∂gaussianReal 0 1) =
      (((realHermite n).eval x : ℝ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [realHermite]
  | one =>
    have hHerm : realHermite 1 = X := by simp [realHermite]
    rw [hHerm]
    simp only [eval_X,pow_one]
    have hZ : Integrable (fun z : ℝ => (z:ℂ)) (gaussianReal 0 1) := by
      exact ((integrable_pow_gaussianReal_zero_one 1).ofReal).congr
        (ae_of_all _ fun z => congrArg Complex.ofReal (pow_one z))
    rw [integral_add (integrable_const _) (hZ.const_mul _),integral_const_mul]
    have hm : (∫ z : ℝ, (z:ℂ) ∂gaussianReal 0 1) = 0 := by
      rw [integral_complex_ofReal]
      have h := gaussianMoment_one
      simpa only [gaussianMoment, pow_one, Complex.ofReal_zero] using congrArg Complex.ofReal h
    simp [hm]
  | more n h₀ h₁ =>
    rw [complexGaussianPower_recurrence,h₀,h₁,show n+2=n+1+1 by omega,
      realHermite_succ (n+1),derivative_realHermite_succ]
    simp only [eval_sub,eval_mul,eval_X,eval_C]
    push_cast
    rfl

end

end AggarwalHuang
