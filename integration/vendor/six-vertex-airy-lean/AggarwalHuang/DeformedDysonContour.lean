import AggarwalHuang.DysonLagrangeContour

/-!
# A Gaussian and Cauchy integral for the deformed Dyson kernel
-/

namespace AggarwalHuang

open Complex Finset MeasureTheory Metric Polynomial ProbabilityTheory Set
open SixVertexJams.Dyson
open scoped BigOperators

noncomputable section

def complexHeatDensity (t : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ)*Complex.exp (-z^2/(2*(t:ℂ)))

theorem differentiable_complexHeatDensity (t : ℝ) :
    Differentiable ℂ (complexHeatDensity t) := by
  unfold complexHeatDensity
  fun_prop

@[simp] theorem complexHeatDensity_ofReal (t z : ℝ) :
    complexHeatDensity t z = (heatDensity t z:ℂ) := by
  simp only [complexHeatDensity,heatDensity,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem map_dysonLagrangePolynomial {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (dysonLagrangePolynomial x i).map Complex.ofRealHom =
      Lagrange.basis Finset.univ (fun j => (x j:ℂ)) i := by
  simp only [dysonLagrangePolynomial,Lagrange.basis,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Lagrange.basisDivisor,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,
    Polynomial.map_X,Complex.ofRealHom_eq_coe,Complex.ofReal_inv,Complex.ofReal_sub]

private theorem integrable_eval_on_gaussianLine (p : Polynomial ℂ) (y s : ℝ) :
    Integrable (fun a : ℝ => p.eval ((y:ℂ)+I*((s*a:ℝ):ℂ))) (gaussianReal 0 1) := by
  let q : Polynomial ℂ := C (y:ℂ)+C (I*(s:ℂ))*X
  convert integrable_eval_complex_gaussian (p.comp q) using 1
  funext a
  simp only [eval_comp,q,eval_add,eval_mul,eval_C,eval_X,Complex.ofReal_mul,mul_assoc]

def dysonStartingPolynomial {n : ℕ} (x : Fin n → ℝ) : Polynomial ℂ :=
  Lagrange.nodal Finset.univ (fun i => (x i:ℂ))

set_option maxHeartbeats 800000 in
/-- The real Gaussian is the integral on the vertical line
`y + i √t ℝ`. The circle encloses every starting particle and lies
strictly to the left of that line. -/
theorem dysonDeformedKernel_eq_gaussian_circleIntegral {n : ℕ} [Nonempty (Fin n)]
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x) (y z : ℝ)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ∀ i, (x i:ℂ) ∈ ball c r)
    (hy : c.re+r < y) :
    (dysonDeformedKernel t x y z : ℂ) =
      (2*Real.pi*I:ℂ)⁻¹ * ∫ a : ℝ,
        let w := (y:ℂ)+I*((Real.sqrt t*a:ℝ):ℂ)
        ∮ v in C(c,r), complexHeatDensity t ((z:ℂ)-v) *
          (dysonStartingPolynomial x).eval w / ((w-v)*(dysonStartingPolynomial x).eval v)
        ∂gaussianReal 0 1 := by
  let w (a : ℝ) := (y:ℂ)+I*((Real.sqrt t*a:ℝ):ℂ)
  let v (i : Fin n) := (x i:ℂ)
  let f (q : ℂ) := complexHeatDensity t ((z:ℂ)-q)
  let h (i : Fin n) (a : ℝ) :=
    ((dysonLagrangePolynomial x i).map Complex.ofRealHom).eval (w a) *
      (heatDensity t (z-x i):ℂ)
  have hInt (i : Fin n) : Integrable (h i) (gaussianReal 0 1) :=
    (integrable_eval_on_gaussianLine _ y (Real.sqrt t)).mul_const _
  have hDifferentiable : Differentiable ℂ f :=
    (differentiable_complexHeatDensity t).comp (differentiable_id.const_sub (z:ℂ))
  have hv : Function.Injective v := Complex.ofReal_injective.comp hx.injective
  have hw (a : ℝ) : w a ∉ closedBall c r := by
    intro ha
    have hDist := mem_closedBall.mp ha
    rw [dist_eq_norm] at hDist
    have hRe : (w a-c).re = y-c.re := by
      simp [w,Complex.sub_re,Complex.add_re,Complex.mul_re]
    have hLe := Complex.re_le_norm (w a-c)
    rw [hRe] at hLe
    linarith
  have hContour (a : ℝ) :
      (∮ q in C(c,r), f q*(dysonStartingPolynomial x).eval (w a) /
        ((w a-q)*(dysonStartingPolynomial x).eval q)) =
        (2*Real.pi*I:ℂ)*∑ i : Fin n, h i a := by
    change (∮ q in C(c,r), f q*(Lagrange.nodal Finset.univ v).eval (w a) /
      ((w a-q)*(Lagrange.nodal Finset.univ v).eval q)) = _
    rw [circleIntegral_lagrangeInterpolation hv hr hc (hw a) hDifferentiable]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [h,v,f]
    rw [map_dysonLagrangePolynomial,← Complex.ofReal_sub,complexHeatDensity_ofReal]
  rw [dysonDeformedKernel_eq_complex_gaussian ht hx]
  change (∑ i : Fin n, (∫ a : ℝ, ((dysonLagrangePolynomial x i).map Complex.ofRealHom).eval
      (w a) ∂gaussianReal 0 1)*(heatDensity t (z-x i):ℂ)) =
    (2*Real.pi*I:ℂ)⁻¹ * ∫ a : ℝ, (∮ q in C(c,r), f q*(dysonStartingPolynomial x).eval (w a) /
      ((w a-q)*(dysonStartingPolynomial x).eval q)) ∂gaussianReal 0 1
  have hIntegrals (i : Fin n) :
      (∫ a : ℝ, ((dysonLagrangePolynomial x i).map Complex.ofRealHom).eval
        (w a) ∂gaussianReal 0 1)*(heatDensity t (z-x i):ℂ) =
        ∫ a : ℝ, h i a ∂gaussianReal 0 1 := by
    rw [← integral_mul_const]
  simp_rw [hIntegrals,hContour]
  rw [← integral_finsetSum _ (fun i _ => hInt i),integral_const_mul,← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero),one_mul]

end

end AggarwalHuang
