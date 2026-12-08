import AggarwalHuang.DysonMorseComplementCountCancellation
import AggarwalHuang.LogNormCurveIntegrationByParts

/-!
# Actual steep count slices reduce to branch-free logarithmic kernels

The descent derivative cancels exactly. Real integration by parts on the
ascent then removes its velocity as well, without a complex logarithm
branch. All remaining terms involve only the actual logarithmic distance.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem re_dysonSteepCount_slice_eq {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E q r : ℝ) (s : ℂ) {w z : ℂ}
    (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t E x w=finiteDysonPhase t E x s-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=finiteDysonPhase t E x s+(r:ℂ))
    (hDeriv : deriv (finiteDysonPhase t E x) w ≠ 0) (V : ℂ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (V*(-(deriv (finiteDysonPhase t E x) w)⁻¹)*((F z)⁻¹*deriv F w/(w-z))).re=
      -Real.exp (-q)*(Real.exp (-r)*(V/(w-z)).re) := by
  intro F
  rw [mul_assoc,dysonSteepCount_descent_velocity_cancel x ht E q r s hw hz hW hZ hDeriv]
  rw [show V*(-(Real.exp (-(q+r)):ℂ)/(w-z))=
    -((Real.exp (-(q+r)):ℂ)*(V/(w-z))) by ring]
  rw [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    show -(q+r)= -q + -r by ring,Real.exp_add]
  ring

theorem dysonSteepCount_outer_slice_real_log_ibp {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E q : ℝ) (hq : 0 < q) (s : ℂ)
    {w : ℂ} (hw : 0 < w.im)
    (hW : finiteDysonPhase t E x w=finiteDysonPhase t E x s-(q:ℂ))
    (hDeriv : deriv (finiteDysonPhase t E x) w ≠ 0)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) {Z V : ℝ → ℂ}
    (hZ : ContinuousOn Z (Icc c d)) (hV : ContinuousOn V (Icc c d))
    (hZD : ∀ r ∈ Ioo c d,HasDerivAt Z (V r) r)
    (hUpper : ∀ r ∈ Icc c d,0 < (Z r).im)
    (hPhase : ∀ r ∈ Icc c d,finiteDysonPhase t E x (Z r)=finiteDysonPhase t E x s+(r:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (∫ r in c..d,(V r*(-(deriv (finiteDysonPhase t E x) w)⁻¹)*
      ((F (Z r))⁻¹*deriv F w/(w-Z r))).re)=
      -Real.exp (-q)*(Real.exp (-c)*Real.log ‖w-Z c‖-
        Real.exp (-d)*Real.log ‖w-Z d‖-∫ r in c..d,Real.exp (-r)*Real.log ‖w-Z r‖) := by
  intro F
  have hNo (r : ℝ) (hr : r ∈ Icc c d) : w ≠ Z r := by
    intro he
    have hEq : finiteDysonPhase t E x w=finiteDysonPhase t E x (Z r) := congrArg _ he
    rw [hW,hPhase r hr] at hEq
    have hRe := congrArg Complex.re hEq
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hRe
    linarith only [hRe,hq,hc,hr.1]
  calc
    _ = ∫ r in c..d,-Real.exp (-q)*(Real.exp (-r)*(V r/(w-Z r)).re) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hcd] at hr
      exact re_dysonSteepCount_slice_eq x ht E q r s hw (hUpper r hr) hW (hPhase r hr) hDeriv (V r)
    _ = -Real.exp (-q)*(∫ r in c..d,Real.exp (-r)*(V r/(w-Z r)).re) :=
      intervalIntegral.integral_const_mul _ _
    _ = _ := by rw [integral_exp_re_div_sub_eq_log_norm_ibp hcd hZ hV hZD w hNo]

theorem abs_dysonSteepCount_outer_slice_real_le_log_norm {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E q : ℝ) (hq : 0 < q) (s : ℂ)
    {w : ℂ} (hw : 0 < w.im)
    (hW : finiteDysonPhase t E x w=finiteDysonPhase t E x s-(q:ℂ))
    (hDeriv : deriv (finiteDysonPhase t E x) w ≠ 0)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) {Z V : ℝ → ℂ}
    (hZ : ContinuousOn Z (Icc c d)) (hV : ContinuousOn V (Icc c d))
    (hZD : ∀ r ∈ Ioo c d,HasDerivAt Z (V r) r)
    (hUpper : ∀ r ∈ Icc c d,0 < (Z r).im)
    (hPhase : ∀ r ∈ Icc c d,finiteDysonPhase t E x (Z r)=finiteDysonPhase t E x s+(r:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    |∫ r in c..d,(V r*(-(deriv (finiteDysonPhase t E x) w)⁻¹)*
      ((F (Z r))⁻¹*deriv F w/(w-Z r))).re| ≤
      Real.exp (-q)*(Real.exp (-c)*|Real.log ‖w-Z c‖|+
        Real.exp (-d)*|Real.log ‖w-Z d‖|+∫ r in c..d,Real.exp (-r)*|Real.log ‖w-Z r‖|) := by
  intro F
  have hNo (r : ℝ) (hr : r ∈ Icc c d) : w ≠ Z r := by
    intro he
    have hEq := congrArg (finiteDysonPhase t E x) he
    rw [hW,hPhase r hr] at hEq
    have hRe := congrArg Complex.re hEq
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hRe
    linarith only [hRe,hq,hc,hr.1]
  have hEq : (∫ r in c..d,(V r*(-(deriv (finiteDysonPhase t E x) w)⁻¹)*
      ((F (Z r))⁻¹*deriv F w/(w-Z r))).re)=
      -Real.exp (-q)*(∫ r in c..d,Real.exp (-r)*(V r/(w-Z r)).re) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hcd] at hr
    exact re_dysonSteepCount_slice_eq x ht E q r s hw (hUpper r hr) hW (hPhase r hr) hDeriv (V r)
  rw [hEq,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_exp_re_div_sub_le_log_norm hcd hZ hV hZD w hNo) (Real.exp_pos _).le

end
end AggarwalHuang
