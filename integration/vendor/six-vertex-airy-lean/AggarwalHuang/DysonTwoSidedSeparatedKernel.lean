import AggarwalHuang.DysonVerticalContourShift
import AggarwalHuang.DysonSeparatedPhaseKernel

/-!
# Actual separated kernels with either exterior vertical contour

The Lagrange circle formula requires the vertical line to lie outside
the circle. Both the left and right lines satisfy this geometry, giving
the two opposite separations needed for the count-variance cycle.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory Metric Polynomial ProbabilityTheory
open SixVertexJams.Dyson
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 600000 in
theorem dysonDeformedKernel_eq_shiftedVertical_circleIntegral_of_real_separation {n : ℕ} [Nonempty (Fin n)]
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) (y z b : ℝ)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ∀ i, (x i:ℂ) ∈ ball c r)
    (hb : r < |b-c.re|) :
    (dysonDeformedKernel t x y z : ℂ) =
      ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) • ((2*Real.pi*I:ℂ)⁻¹ * ∫ a : ℝ,
        let w := (b:ℂ)+(a:ℂ)*I
        (∮ v in C(c,r), complexHeatDensity t ((z:ℂ)-v) *
          (dysonStartingPolynomial x).eval w / ((w-v)*(dysonStartingPolynomial x).eval v)) *
          Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))) := by
  let w (a : ℝ) := (b:ℂ)+(a:ℂ)*I
  let p (i : Fin n) := (dysonLagrangePolynomial x i).map Complex.ofRealHom
  let H (i : Fin n) (a : ℝ) := gaussianInverseHeatIntegrand (p i) t y (w a) *
    (heatDensity t (z-x i):ℂ)
  have hInt (i : Fin n) : Integrable (H i) :=
    (integrable_gaussianInverseHeatIntegrand_vertical (p i) ht y b).mul_const _
  let f (v : ℂ) := complexHeatDensity t ((z:ℂ)-v)
  have hf : Differentiable ℂ f :=
    (differentiable_complexHeatDensity t).comp (differentiable_id.const_sub (z:ℂ))
  have hw (a : ℝ) : w a ∉ closedBall c r := by
    intro ha
    have hDist := mem_closedBall.mp ha
    rw [dist_eq_norm] at hDist
    have hRe : (w a-c).re = b-c.re := by simp [w,Complex.sub_re,Complex.add_re,Complex.mul_re]
    have hReal := Complex.abs_re_le_norm (w a-c)
    rw [hRe] at hReal
    exact hb.not_ge (hReal.trans hDist)
  have hContour (a : ℝ) :
      (∮ v in C(c,r), f v * (dysonStartingPolynomial x).eval (w a) /
          ((w a-v)*(dysonStartingPolynomial x).eval v)) *
        Complex.exp ((w a-(y:ℂ))^2/((2*t:ℝ):ℂ)) = (2*Real.pi*I:ℂ)*∑ i, H i a := by
    unfold dysonStartingPolynomial
    rw [circleIntegral_lagrangeInterpolation (x := fun i => (x i:ℂ))
      (Complex.ofReal_injective.comp hx.injective) hr hc
      (hw a) hf,mul_assoc,Finset.sum_mul]
    apply congrArg (fun v : ℂ => (2 * Real.pi * I : ℂ) * v)
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f,H,p,gaussianInverseHeatIntegrand]
    rw [map_dysonLagrangePolynomial,← Complex.ofReal_sub,complexHeatDensity_ofReal]
    ring
  rw [dysonDeformedKernel_eq_complex_gaussian ht hx]
  change (∑ i : Fin n, (∫ a : ℝ, (p i).eval ((y:ℂ)+I*((Real.sqrt t*a:ℝ):ℂ))
    ∂gaussianReal 0 1) * (heatDensity t (z-x i):ℂ)) = _
  have hTerm (i : Fin n) :
      (∫ a : ℝ, (p i).eval ((y:ℂ)+I*((Real.sqrt t*a:ℝ):ℂ)) ∂gaussianReal 0 1) *
        (heatDensity t (z-x i):ℂ) =
      ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) * (∫ a, H i a) := by
    rw [integral_eval_imaginaryGaussian_eq_verticalLine _ ht y b,Complex.real_smul,
      mul_assoc,← integral_mul_const]
  simp_rw [hTerm,Complex.real_smul]
  change (∑ i, ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) * (∫ a, H i a)) =
    ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) * ((2*Real.pi*I:ℂ)⁻¹ * ∫ a,
      (∮ v in C(c,r), f v * (dysonStartingPolynomial x).eval (w a) /
        ((w a-v)*(dysonStartingPolynomial x).eval v)) *
        Complex.exp ((w a-(y:ℂ))^2/((2*t:ℝ):ℂ)))
  simp_rw [hContour]
  have hPi : (2*Real.pi*I:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hInt i),integral_const_mul]
  congr 1
  rw [← mul_assoc,inv_mul_cancel₀ hPi,one_mul]

theorem dysonDeformedKernel_eq_separatedPhase_of_real_separation {n : ℕ} [Nonempty (Fin n)]
    {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < |c|)
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i, |x i| < r) (y z : ℝ) :
    (dysonDeformedKernel t x y z:ℂ) = ((2*Real.pi*t:ℝ):ℂ)⁻¹*
      ((2*Real.pi*I:ℂ)⁻¹*∫ a : ℝ, ∮ v in C((0:ℂ),r),
        let w := (c:ℂ)+(a:ℂ)*I
        Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t z x v)/(w-v)) := by
  let B := (Real.sqrt (2*Real.pi*t))⁻¹
  let W (a : ℝ) := (c:ℂ)+(a:ℂ)*I
  let H (a : ℝ) (v : ℂ) := complexHeatDensity t ((z:ℂ)-v)*(dysonStartingPolynomial x).eval (W a)/
    ((W a-v)*(dysonStartingPolynomial x).eval v)
  let P (a : ℝ) := Complex.exp (((W a)-(y:ℂ))^2/((2*t:ℝ):ℂ))
  let J (a : ℝ) (v : ℂ) := Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t z x v)/(W a-v)
  have hNodes (i : Fin n) : (x i:ℂ) ∈ ball (0:ℂ) r := by
    simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hInside i
  have hK : (dysonDeformedKernel t x y z:ℂ) =
      (B:ℂ)*((2*Real.pi*I:ℂ)⁻¹*∫ a : ℝ, (∮ v in C((0:ℂ),r), H a v)*P a) := by
    rw [dysonDeformedKernel_eq_shiftedVertical_circleIntegral_of_real_separation ht hx y z c hr hNodes (by simpa using hc),
      Complex.real_smul]
  have hF (a : ℝ) : (∮ v in C((0:ℂ),r), H a v)*P a = (B:ℂ)*(∮ v in C((0:ℂ),r), J a v) := by
    have hPull : (∮ v in C((0:ℂ),r), H a v)*P a = ∮ v in C((0:ℂ),r), H a v*P a := by
      have h (v : ℂ) : H a v*P a = P a • H a v := by simp [smul_eq_mul,mul_comm]
      simp_rw [h,circleIntegral.integral_smul,smul_eq_mul,mul_comm]
    rw [hPull,← circleIntegral.integral_const_mul]
    apply circleIntegral.integral_congr hr.le
    intro v hv
    have hV : ‖v‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hv
    have hRe : (W a).re=c := by simp [W,Complex.add_re,Complex.mul_re]
    have hw (i : Fin n) : W a ≠ (x i:ℂ) := by
      intro he
      have h := congrArg Complex.re he
      rw [hRe,Complex.ofReal_re] at h
      rw [h] at hc
      exact (not_lt_of_ge hc.le) (hInside i)
    have hv' (i : Fin n) : v ≠ (x i:ℂ) := by
      intro he
      rw [he,Complex.norm_real,Real.norm_eq_abs] at hV
      exact (hInside i).ne hV
    have hWV : W a ≠ v := by
      intro he
      have h := Complex.abs_re_le_norm v
      rw [←he,hRe] at h
      have hWV : ‖W a‖=r := he ▸ hV
      exact hc.not_ge (h.trans_eq hWV)
    exact dysonHeatContour_integrand_eq_phase x t y z hw hv' hWV
  rw [hK]
  simp_rw [hF,integral_const_mul]
  have hB : (B:ℂ)*(B:ℂ)=((2*Real.pi*t:ℝ):ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_inv]
    congr 1
    unfold B
    rw [← pow_two,inv_pow,Real.sq_sqrt (by positivity)]
  change (B:ℂ)*((2*Real.pi*I:ℂ)⁻¹*((B:ℂ)*∫ a : ℝ, ∮ v in C((0:ℂ),r), J a v)) =
    ((2*Real.pi*t:ℝ):ℂ)⁻¹*((2*Real.pi*I:ℂ)⁻¹*∫ a : ℝ, ∮ v in C((0:ℂ),r), J a v)
  rw [← hB]
  ring

end
end AggarwalHuang
