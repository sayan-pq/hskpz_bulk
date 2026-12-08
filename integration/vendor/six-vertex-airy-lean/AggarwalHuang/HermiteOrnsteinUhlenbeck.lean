import AggarwalHuang.HermiteGaussian

/-!
# Hermite eigenfunctions of the Gaussian time transition
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Polynomial

noncomputable section

theorem derivative_realHermite_succ (n : ℕ) :
    derivative (realHermite (n+1)) = C ((n:ℝ)+1)*realHermite n := by
  induction n with
  | zero =>
    simp [realHermite]
  | succ n ih =>
    rw [realHermite_succ (n+1),derivative_sub,derivative_mul,derivative_X,
      one_mul,ih,derivative_C_mul]
    have he : X*(C ((n:ℝ)+1)*realHermite n) - C ((n:ℝ)+1)*derivative (realHermite n) =
        C ((n:ℝ)+1)*realHermite (n+1) := by rw [realHermite_succ n]; ring
    rw [add_sub_assoc,he]
    push_cast
    rw [show C ((n:ℝ)+1+1) = C ((n:ℝ)+1)+1 by simp only [map_add,map_one]]
    ring

private def affinePolynomial (a b : ℝ) : Polynomial ℝ := C a+C b*X

private theorem eval_affinePolynomial (a b z : ℝ) :
    (affinePolynomial a b).eval z = a+b*z := by simp [affinePolynomial]

theorem integrable_eval_affine_gaussian (p : Polynomial ℝ) (a b : ℝ) :
    Integrable (fun z : ℝ => p.eval (a+b*z)) (gaussianReal 0 1) := by
  simpa only [eval_comp,eval_affinePolynomial] using
    integrable_eval_gaussian (p.comp (affinePolynomial a b))

private theorem integral_mul_eval_affine_eq_derivative (p : Polynomial ℝ) (a b : ℝ) :
    (∫ z, z*p.eval (a+b*z) ∂gaussianReal 0 1) =
      b * ∫ z, p.derivative.eval (a+b*z) ∂gaussianReal 0 1 := by
  have h := integral_mul_eval_eq_derivative (p.comp (affinePolynomial a b))
  rw [derivative_comp,show derivative (affinePolynomial a b) = C b by simp [affinePolynomial]] at h
  simp only [eval_mul,eval_comp,eval_affinePolynomial,eval_C] at h
  rw [integral_const_mul] at h
  exact h

private theorem integral_eval_realHermite_affine_succ (n : ℕ) (a b : ℝ) :
    (∫ z, (realHermite (n+1)).eval (a+b*z) ∂gaussianReal 0 1) =
      a*(∫ z, (realHermite n).eval (a+b*z) ∂gaussianReal 0 1) +
        (b^2-1)*(∫ z, (derivative (realHermite n)).eval (a+b*z) ∂gaussianReal 0 1) := by
  let p := realHermite n
  have h := integral_mul_eval_affine_eq_derivative p a b
  have hProd :
      Integrable (fun z : ℝ => z*p.eval (a+b*z)) (gaussianReal 0 1) := by
    have hI := integrable_eval_gaussian (X*(p.comp (affinePolynomial a b)))
    convert hI using 1
    ext z
    simp [Polynomial.eval_mul,eval_affinePolynomial]
  have hSum :
      (fun z : ℝ => (a+b*z)*p.eval (a+b*z)) =
        (fun z : ℝ => a*p.eval (a+b*z)+b*(z*p.eval (a+b*z))) := by funext z; ring
  have hInt :
      Integrable (fun z : ℝ => (a+b*z)*p.eval (a+b*z)) (gaussianReal 0 1) := by
    rw [hSum]
    exact ((integrable_eval_affine_gaussian p a b).const_mul a).add (hProd.const_mul b)
  rw [realHermite_succ]
  simp only [eval_sub,eval_mul,eval_X]
  change (∫ z, (a+b*z)*p.eval (a+b*z) - p.derivative.eval (a+b*z) ∂gaussianReal 0 1) = _
  rw [integral_sub hInt (integrable_eval_affine_gaussian p.derivative a b),hSum,
    integral_add ((integrable_eval_affine_gaussian p a b).const_mul a) (hProd.const_mul b),
    integral_const_mul,integral_const_mul,h]
  ring

/-- Hermite polynomials diagonalize the stationary OU transition.
Here `ρ` is the time correlation and `b` is the noise amplitude. -/
theorem integral_realHermite_ou (n : ℕ) (x ρ b : ℝ) (hb : b^2 = 1-ρ^2) :
    (∫ z, (realHermite n).eval (ρ*x+b*z) ∂gaussianReal 0 1) =
      ρ^n * (realHermite n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [realHermite,hermite_zero]
  | one =>
    rw [integral_eval_realHermite_affine_succ,realHermite_succ]
    simp [realHermite,hermite_zero]
  | more n h₀ h₁ =>
    rw [show n+2=n+1+1 by omega,integral_eval_realHermite_affine_succ,h₁,
      derivative_realHermite_succ]
    simp_rw [eval_mul,eval_C,integral_const_mul,h₀]
    rw [realHermite_succ (n+1)]
    simp only [eval_sub,eval_mul,eval_X,derivative_realHermite_succ,eval_C,hb]
    rw [pow_succ ρ (n+1),pow_succ ρ n]
    ring

theorem integral_gaussianHermite_ou (n : ℕ) (x ρ b : ℝ) (hb : b^2 = 1-ρ^2) :
    (∫ z, gaussianHermite n (ρ*x+b*z) ∂gaussianReal 0 1) = ρ^n * gaussianHermite n x := by
  simp only [gaussianHermite,integral_div,integral_realHermite_ou n x ρ b hb,mul_div_assoc]

end

end AggarwalHuang
