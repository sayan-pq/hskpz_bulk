import AggarwalHuang.DysonCenteredKernelPhase

/-!
# Exact normalized phase formula on separated contours
-/

namespace AggarwalHuang

open Set Complex MeasureTheory Metric

noncomputable section

/-- The separated contour kernel written with the two complex phases
and a single resolvent pole. -/
theorem dysonDeformedKernel_eq_separatedPhase {n : ℕ} [Nonempty (Fin n)]
    {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c)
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
    rw [dysonDeformedKernel_eq_shiftedVertical_circleIntegral ht hx y z c hr hNodes (by simpa using hc),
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
      exact (not_lt_of_ge (h.symm ▸ hc.le)) (abs_lt.mp (hInside i)).2
    have hv' (i : Fin n) : v ≠ (x i:ℂ) := by
      intro he
      rw [he,Complex.norm_real,Real.norm_eq_abs] at hV
      exact (hInside i).ne hV
    have hWV : W a ≠ v := by
      intro he
      have h := (Complex.re_le_norm v).trans_eq hV
      rw [← he,hRe] at h
      exact hc.not_ge h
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
