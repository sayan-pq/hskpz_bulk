import AggarwalHuang.DysonCenteredKernelPhase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A deformed diagonal kernel bound from separating circle and line
-/

namespace AggarwalHuang

open Complex Set MeasureTheory Metric
open SixVertexJams.Dyson

noncomputable section

/-- A real phase bound on the separated circle and vertical line gives
an explicit diagonal kernel bound. -/
theorem abs_dysonDeformedKernel_diag_le_of_circle_phase {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c)
    (hX : ∀ i, |x i| < r) (y A : ℝ) {D : ℝ} (hD : 0 < D)
    (hPhase : ∀ (a : ℝ) (v : ℂ), ‖v‖=r →
      (finiteDysonPhase t y x ((c:ℂ)+(a:ℂ)*I)).re-(finiteDysonPhase t y x v).re ≤ -A-D*a^2) :
    |dysonDeformedKernel t x y y| ≤
      ((Real.sqrt (2*Real.pi*t))⁻¹)^2*(r/(c-r))*Real.sqrt (Real.pi/D)*Real.exp (-A) := by
  let B := (Real.sqrt (2*Real.pi*t))⁻¹
  let w (a : ℝ) := (c:ℂ)+(a:ℂ)*I
  let H (a : ℝ) (v : ℂ) := complexHeatDensity t ((y:ℂ)-v)*(dysonStartingPolynomial x).eval (w a) /
    ((w a-v)*(dysonStartingPolynomial x).eval v)
  let P (a : ℝ) := Complex.exp (((w a)-(y:ℂ))^2/((2*t:ℝ):ℂ))
  let F (a : ℝ) := (∮ v in C((0:ℂ),r), H a v)*P a
  have hB : 0 ≤ B := by unfold B; positivity
  have hw (a : ℝ) : (w a).re=c := by simp [w,Complex.add_re,Complex.mul_re]
  have hInside (i : Fin n) : (x i:ℂ) ∈ ball (0:ℂ) r := by
    simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hX i
  have hKernel : (dysonDeformedKernel t x y y:ℂ) = (B:ℂ)*((2*Real.pi*I:ℂ)⁻¹*(∫ a, F a)) := by
    rw [dysonDeformedKernel_eq_shiftedVertical_circleIntegral ht hx y y c hr hInside (by simpa using hc),
      Complex.real_smul]
  let C : ℝ := (2*Real.pi*r)*(B/(c-r))*Real.exp (-A)
  have hInt (a : ℝ) : ‖F a‖ ≤ C*Real.exp (-D*a^2) := by
    have hPull : F a = ∮ v in C((0:ℂ),r), H a v*P a := by
      unfold F
      have h (v : ℂ) : H a v*P a = P a • H a v := by simp [smul_eq_mul,mul_comm]
      simp_rw [h,circleIntegral.integral_smul,smul_eq_mul,mul_comm]
    rw [hPull]
    have hSep (v : ℂ) (hv : ‖v‖=r) : c-r ≤ ‖w a-v‖ := by
      have h := Complex.re_le_norm (w a-v)
      have hv' : v.re ≤ r := (Complex.re_le_norm v).trans_eq hv
      rw [Complex.sub_re,hw] at h
      linarith only [h,hv']
    have hW (i : Fin n) : w a ≠ (x i:ℂ) := by
      intro h
      have hh := congrArg Complex.re h
      rw [hw,Complex.ofReal_re] at hh
      linarith [(abs_lt.mp (hX i)).2,hc]
    have hV {v : ℂ} (hv : ‖v‖=r) (i : Fin n) : v ≠ (x i:ℂ) := by
      intro h
      rw [h,Complex.norm_real,Real.norm_eq_abs] at hv
      exact (hX i).ne hv
    have hWF {v : ℂ} (hv : ‖v‖=r) : w a ≠ v := by
      intro h
      have h := hSep v hv
      rw [show w a=v from ‹w a=v›,sub_self,norm_zero] at h
      linarith
    have hPoint (v : ℂ) (hv : v ∈ sphere (0:ℂ) r) :
        ‖H a v*P a‖ ≤ (B/(c-r))*Real.exp (-A)*Real.exp (-D*a^2) := by
      have hv' : ‖v‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hv
      unfold H P
      rw [dysonHeatContour_integrand_eq_phase x t y y (hW) (hV hv') (hWF hv'),
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hB,norm_div,Complex.norm_exp,sub_re]
      have hp := Real.exp_le_exp.mpr (hPhase a v hv')
      have hInv := div_le_div_of_nonneg_left (Real.exp_nonneg (-A-D*a^2)) (sub_pos.mpr hc) (hSep v hv')
      have hBnd := (div_le_div_of_nonneg_right hp (norm_nonneg _)).trans hInv
      refine (mul_le_mul_of_nonneg_left hBnd hB).trans_eq ?_
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    refine (circleIntegral.norm_integral_le_of_norm_le_const hr.le hPoint).trans_eq ?_
    unfold C
    ring
  have hDom : Integrable (fun a : ℝ => C*Real.exp (-D*a^2)) volume :=
    (integrable_exp_neg_mul_sq hD).const_mul _
  have hJ := norm_integral_le_of_norm_le hDom (ae_of_all _ hInt)
  have hNorm : ‖(2*Real.pi*I:ℂ)⁻¹‖=(2*Real.pi)⁻¹ := by simp [Real.pi_pos.le]
  have hP : 0 < (2*Real.pi:ℝ) := Real.two_pi_pos
  rw [integral_const_mul,integral_gaussian] at hJ
  calc
    |dysonDeformedKernel t x y y| = ‖(dysonDeformedKernel t x y y:ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs]
    _ ≤ B*((2*Real.pi)⁻¹*(C*Real.sqrt (Real.pi/D))) := by
      rw [hKernel,norm_mul,norm_mul,hNorm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hP.le)) hB
    _ = _ := by
      unfold C
      have hInv : (2*Real.pi)⁻¹*(2*Real.pi)=1 := inv_mul_cancel₀ hP.ne'
      linear_combination (B^2*(r/(c-r))*Real.exp (-A)*Real.sqrt (Real.pi/D))*hInv

end
end AggarwalHuang
