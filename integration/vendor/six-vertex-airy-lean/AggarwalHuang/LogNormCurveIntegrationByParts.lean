import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Branch-free real-logarithm integration by parts along complex curves

The real function `log ‖w-Z r‖` is differentiable whenever the curve
avoids the fixed pole.  Squared norms give its derivative without a
complex logarithm branch.  Genuine C¹ curve data then give continuity,
integrability, and the exact exponentially weighted finite-interval
integration-by-parts identity.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem hasDerivAt_log_norm_sub_curve {Z : ℝ → ℂ} {V w : ℂ} {r : ℝ}
    (hZ : HasDerivAt Z V r) (hNo : w ≠ Z r) :
    HasDerivAt (fun q => Real.log ‖w-Z q‖) (-(V/(w-Z r)).re) r := by
  have hD : HasDerivAt (fun q => w-Z q) (-V) r := hZ.const_sub w
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hD
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hD
  have hSq : HasDerivAt (fun q => Complex.normSq (w-Z q))
      (2*(w-Z r).re*(-V).re+2*(w-Z r).im*(-V).im) r := by
    convert (hRe.pow 2).add (hIm.pow 2) using 1
    · funext q
      simp only [Complex.normSq_apply,pow_two,Pi.add_apply,Pi.mul_apply,Function.comp_apply,
        Complex.reCLM_apply,Complex.imCLM_apply]
    · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Complex.reCLM_apply,Complex.imCLM_apply,
        Function.comp_apply]
  have hNZ : Complex.normSq (w-Z r) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr hNo)).ne'
  have h := (hSq.log hNZ).div_const 2
  convert h using 1
  · funext q
    rw [Complex.normSq_eq_norm_sq,Real.log_pow]
    ring
  · rw [Complex.div_re]
    simp only [Complex.neg_re,Complex.neg_im]
    ring

theorem continuousOn_log_norm_sub_curve {Z : ℝ → ℂ} {S : Set ℝ} (hZ : ContinuousOn Z S)
    (w : ℂ) (hNo : ∀ r ∈ S,w ≠ Z r) :
    ContinuousOn (fun r => Real.log ‖w-Z r‖) S :=
  (continuousOn_const.sub hZ).norm.log (fun r hr => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hNo r hr)))

theorem continuousOn_re_div_sub_curve {Z V : ℝ → ℂ} {S : Set ℝ}
    (hZ : ContinuousOn Z S) (hV : ContinuousOn V S) (w : ℂ) (hNo : ∀ r ∈ S,w ≠ Z r) :
    ContinuousOn (fun r => (V r/(w-Z r)).re) S :=
  Complex.continuous_re.comp_continuousOn
    (hV.div (continuousOn_const.sub hZ) (fun r hr => sub_ne_zero.mpr (hNo r hr)))

theorem intervalIntegrable_exp_re_div_sub_curve {Z V : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hZ : ContinuousOn Z (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (w : ℂ) (hNo : ∀ r ∈ Icc a b,w ≠ Z r) :
    IntervalIntegrable (fun r => Real.exp (-r)*(V r/(w-Z r)).re) volume a b :=
  ((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
    (continuousOn_re_div_sub_curve hZ hV w hNo)).intervalIntegrable_of_Icc hab

theorem intervalIntegrable_exp_log_norm_sub_curve {Z : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hZ : ContinuousOn Z (Icc a b))
    (w : ℂ) (hNo : ∀ r ∈ Icc a b,w ≠ Z r) :
    IntervalIntegrable (fun r => Real.exp (-r)*Real.log ‖w-Z r‖) volume a b :=
  ((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
    (continuousOn_log_norm_sub_curve hZ w hNo)).intervalIntegrable_of_Icc hab

/-- Exact real-logarithm integration by parts.  All continuity and
integrability requirements follow from the actual C¹ curve and its
avoidance of the pole; no complex logarithm branch is assumed. -/
theorem integral_exp_re_div_sub_eq_log_norm_ibp {Z V : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hZ : ContinuousOn Z (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hDeriv : ∀ r ∈ Ioo a b,HasDerivAt Z (V r) r)
    (w : ℂ) (hNo : ∀ r ∈ Icc a b,w ≠ Z r) :
    (∫ r in a..b,Real.exp (-r)*(V r/(w-Z r)).re)=
      Real.exp (-a)*Real.log ‖w-Z a‖-Real.exp (-b)*Real.log ‖w-Z b‖-
        ∫ r in a..b,Real.exp (-r)*Real.log ‖w-Z r‖ := by
  let L (r : ℝ) := Real.log ‖w-Z r‖
  let Q (r : ℝ) := (V r/(w-Z r)).re
  have hL : ContinuousOn L (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_log_norm_sub_curve hZ w hNo
  have hQ : ContinuousOn Q (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_re_div_sub_curve hZ hV w hNo
  have hE : Continuous (fun r : ℝ => Real.exp (-r)) := Real.continuous_exp.comp continuous_id.neg
  have hED (r : ℝ) : HasDerivAt (fun q : ℝ => Real.exp (-q)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_id r).neg.exp
  have hLD (r : ℝ) (hr : r ∈ Ioo (min a b) (max a b)) : HasDerivAt L (-Q r) r := by
    rw [min_eq_left hab,max_eq_right hab] at hr
    exact hasDerivAt_log_norm_sub_curve (hDeriv r hr) (hNo r ⟨hr.1.le,hr.2.le⟩)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hE.continuousOn hL (fun r _ => hED r) hLD
    (hE.neg.intervalIntegrable a b) hQ.neg.intervalIntegrable
  change (∫ r in a..b,Real.exp (-r)*(-Q r))=
    Real.exp (-b)*L b-Real.exp (-a)*L a-∫ r in a..b,(-Real.exp (-r))*L r at h
  simp_rw [mul_neg,neg_mul] at h
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_neg] at h
  change (∫ r in a..b,Real.exp (-r)*Q r)=
    Real.exp (-a)*L a-Real.exp (-b)*L b-∫ r in a..b,Real.exp (-r)*L r
  linarith only [h]

/-- Signed pole cancellation reduces the absolute integral to real
logarithmic boundary terms and an absolute logarithmic integral. -/
theorem abs_integral_exp_re_div_sub_le_log_norm {Z V : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hZ : ContinuousOn Z (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hDeriv : ∀ r ∈ Ioo a b,HasDerivAt Z (V r) r)
    (w : ℂ) (hNo : ∀ r ∈ Icc a b,w ≠ Z r) :
    |∫ r in a..b,Real.exp (-r)*(V r/(w-Z r)).re| ≤
      Real.exp (-a)*|Real.log ‖w-Z a‖|+Real.exp (-b)*|Real.log ‖w-Z b‖|+
        ∫ r in a..b,Real.exp (-r)*|Real.log ‖w-Z r‖| := by
  rw [integral_exp_re_div_sub_eq_log_norm_ibp hab hZ hV hDeriv w hNo]
  have hI : |∫ r in a..b,Real.exp (-r)*Real.log ‖w-Z r‖| ≤
      ∫ r in a..b,Real.exp (-r)*|Real.log ‖w-Z r‖| := by
    simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using
      (intervalIntegral.abs_integral_le_integral_abs (f := fun r => Real.exp (-r)*Real.log ‖w-Z r‖) hab)
  calc
    _ ≤ |Real.exp (-a)*Real.log ‖w-Z a‖-Real.exp (-b)*Real.log ‖w-Z b‖|+
        |∫ r in a..b,Real.exp (-r)*Real.log ‖w-Z r‖| := abs_sub _ _
    _ ≤ (|Real.exp (-a)*Real.log ‖w-Z a‖|+|Real.exp (-b)*Real.log ‖w-Z b‖|)+
        ∫ r in a..b,Real.exp (-r)*|Real.log ‖w-Z r‖| := add_le_add (abs_sub _ _) hI
    _ = _ := by rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]

end
end AggarwalHuang
