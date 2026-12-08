import AggarwalHuang.DeformedDysonKernel
import AggarwalHuang.HermiteComplexMoments

/-!
# Gaussian inversion of monomials

The inverse Gaussian heat operator on a monomial is the appropriately
scaled Hermite polynomial. Its imaginary Gaussian integral will be
used to express the deformed projection kernel by contours.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Polynomial Complex
open SixVertexJams.Brownian
open scoped NNReal

noncomputable section

theorem integral_shift_realHermite (a : ℝ) (n : ℕ) :
    (∫ z, (realHermite n).eval (z+a) ∂gaussianReal 0 1) = a^n := by
  induction n with
  | zero => simp [realHermite,hermite_zero]
  | succ n ih =>
    let P := realHermite n
    let F := P.comp (X+C a)
    have hF (z : ℝ) : F.eval z = P.eval (z+a) := by simp [F,eval_comp]
    have hD (z : ℝ) : F.derivative.eval z = P.derivative.eval (z+a) := by
      simp [F,derivative_comp,eval_comp]
    have hInt : Integrable (fun z : ℝ => P.eval (z+a)) (gaussianReal 0 1) := by
      simpa only [hF] using integrable_eval_gaussian F
    have hDeriv : Integrable (fun z : ℝ => P.derivative.eval (z+a)) (gaussianReal 0 1) := by
      simpa only [hD] using integrable_eval_gaussian F.derivative
    have hMul : Integrable (fun z : ℝ => z*P.eval (z+a)) (gaussianReal 0 1) := by
      convert integrable_eval_gaussian (X*F) using 1
      funext z
      rw [eval_mul,eval_X,hF]
    have hIBP := integral_mul_eval_eq_derivative F
    simp only [hF,hD] at hIBP
    have hEq (z : ℝ) : (realHermite (n+1)).eval (z+a) =
        z*P.eval (z+a)+a*P.eval (z+a)-P.derivative.eval (z+a) := by
      simp only [realHermite_succ,eval_sub,eval_mul,eval_X,P]
      ring
    simp_rw [hEq]
    let g₁ (z : ℝ) := z*P.eval (z+a)
    let g₂ (z : ℝ) := a*P.eval (z+a)
    let g₃ (z : ℝ) := P.derivative.eval (z+a)
    change (∫ z, (g₁+g₂-g₃) z ∂gaussianReal 0 1) = _
    have hG₁ : Integrable g₁ (gaussianReal 0 1) := hMul
    have hG₂ : Integrable g₂ (gaussianReal 0 1) := hInt.const_mul a
    have hG₃ : Integrable g₃ (gaussianReal 0 1) := hDeriv
    rw [show (∫ z, (g₁+g₂-g₃) z ∂gaussianReal 0 1) =
      (∫ z, (g₁+g₂) z ∂gaussianReal 0 1) -
        (∫ z, g₃ z ∂gaussianReal 0 1) from integral_sub (hG₁.add hG₂) hG₃,
      show (∫ z, (g₁+g₂) z ∂gaussianReal 0 1) =
        (∫ z, g₁ z ∂gaussianReal 0 1) + (∫ z, g₂ z ∂gaussianReal 0 1)
          from integral_add hG₁ hG₂]
    dsimp only [g₁,g₂,g₃]
    rw [integral_const_mul,hIBP]
    change ((∫ z, P.derivative.eval (z+a) ∂gaussianReal 0 1) +
      a*(∫ z, (realHermite n).eval (z+a) ∂gaussianReal 0 1)) -
        (∫ z, P.derivative.eval (z+a) ∂gaussianReal 0 1) = a^(n+1)
    rw [ih,pow_succ]
    ring

def gaussianInverseMonomial (t : ℝ) (n : ℕ) : Polynomial ℝ :=
  C (Real.sqrt t^n)*(realHermite n).comp (C ((Real.sqrt t)⁻¹)*X)

theorem gaussianInverseMonomial_eval (t : ℝ) (n : ℕ) (x : ℝ) :
    (gaussianInverseMonomial t n).eval x = Real.sqrt t^n*(realHermite n).eval (x/Real.sqrt t) := by
  simp only [gaussianInverseMonomial,eval_mul,eval_C,eval_comp,eval_X,inv_mul_eq_div]

theorem integral_gaussianInverseMonomial {t : ℝ} (ht : 0 < t) (n : ℕ) (a : ℝ) :
    (∫ y, (gaussianInverseMonomial t n).eval y ∂gaussianReal a t.toNNReal) = a^n := by
  let R := Real.sqrt t
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  have hR₂ : R^2 = t := Real.sq_sqrt ht.le
  have hScale : (gaussianReal 0 1).map (fun z : ℝ => R*z) = gaussianReal 0 t.toNNReal := by
    have h := gaussianReal_map_const_mul (μ := (0:ℝ)) (v := (1:ℝ≥0)) R
    rw [mul_zero, mul_one] at h
    exact h.trans (congrArg (gaussianReal 0)
      (NNReal.eq (hR₂.trans (Real.coe_toNNReal _ ht.le).symm)))
  have hS : Measurable (fun z : ℝ => R*z) := measurable_const.mul measurable_id'
  have hA : Measurable (fun z : ℝ => z+a) := measurable_id'.add_const _
  have hMap : (gaussianReal 0 1).map (fun z : ℝ => R*z+a) = gaussianReal a t.toNNReal := by
    change (gaussianReal 0 1).map ((fun z : ℝ => z+a) ∘ (fun z : ℝ => R*z)) = _
    rw [← Measure.map_map hA hS,hScale,gaussianReal_map_add_const,zero_add]
  have hM : Measurable (fun z : ℝ => R*z+a) := hA.comp hS
  rw [←hMap,integral_map hM.aemeasurable (gaussianInverseMonomial t n).continuous.aestronglyMeasurable]
  have hArg (z : ℝ) : (R*z+a)/R = z+a/R := by
    rw [add_div,mul_div_cancel_left₀ _ hR.ne']
  have hEe (z : ℝ) : (gaussianInverseMonomial t n).eval (R*z+a) =
      R^n*(realHermite n).eval (z+a/R) := by
    rw [gaussianInverseMonomial_eval]
    change R^n*(realHermite n).eval ((R*z+a)/R) = _
    rw [hArg]
  simp_rw [hEe]
  rw [integral_const_mul,integral_shift_realHermite,← mul_pow,mul_div_cancel₀ _ hR.ne']

theorem integral_imaginary_gaussian_monomial {t : ℝ} (ht : 0 < t) (n : ℕ) (y : ℝ) :
    (∫ z : ℝ, ((y:ℂ)+I*((Real.sqrt t*z:ℝ):ℂ))^n ∂gaussianReal 0 1) =
      (((gaussianInverseMonomial t n).eval y : ℝ) : ℂ) := by
  let R := Real.sqrt t
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  have hEq (z : ℝ) : ((y:ℂ)+I*((R*z:ℝ):ℂ))^n =
      (R:ℂ)^n*((((y/R):ℝ):ℂ)+I*(z:ℂ))^n := by
    rw [← mul_pow]
    congr 1
    push_cast
    field_simp [ofReal_ne_zero.mpr hR.ne']
  change (∫ z : ℝ, ((y:ℂ)+I*((R*z:ℝ):ℂ))^n ∂gaussianReal 0 1) = _
  simp_rw [hEq]
  rw [integral_const_mul,integral_complexGaussianPower,gaussianInverseMonomial_eval]
  push_cast
  rfl

end

end AggarwalHuang
