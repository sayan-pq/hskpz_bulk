import AggarwalHuang.CurveExponentialTwoPoleArm

/-! # Global half-plane bounds for the explicit exponential logarithmic primitive -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000

theorem norm_exponentialLogRemainderSlope_le_of_re_lower {K : ℝ} (hK : 0 ≤ K)
    {z : ℂ} (hz : -K ≤ z.re) : ‖exponentialLogRemainderSlope z‖ ≤ Real.exp K := by
  by_cases hZero : z=0
  · rw [hZero,exponentialLogRemainderSlope_zero,norm_neg,norm_one]
    exact Real.one_le_exp hK
  have hD (w : ℂ) : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-w)) w := by
    simpa using (hasDerivAt_id w).neg.cexp
  have hBound (w : ℂ) (hw : -K ≤ w.re) : ‖-Complex.exp (-w)‖ ≤ Real.exp K := by
    rw [norm_neg,Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith only [hw])
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hD w).hasDerivWithinAt) hBound (convex_halfSpace_re_ge (-K))
    (by simpa only [Complex.zero_re] using neg_nonpos.mpr hK : -K ≤ (0:ℂ).re) hz
  simp only [neg_zero,Complex.exp_zero,sub_zero] at h
  rw [exponentialLogRemainderSlope_of_ne hZero,norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hZero)).mpr h

theorem norm_exponentialLogRemainder_le_of_re_lower {K : ℝ} (hK : 0 ≤ K)
    {z : ℂ} (hz : -K ≤ z.re) : ‖exponentialLogRemainder z‖ ≤ Real.exp K*‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hasDerivAt_exponentialLogRemainder w).hasDerivWithinAt)
    (fun w hw => norm_exponentialLogRemainderSlope_le_of_re_lower hK hw)
    (convex_halfSpace_re_ge (-K))
    (by simpa only [Complex.zero_re] using neg_nonpos.mpr hK : -K ≤ (0:ℂ).re) hz
  simpa only [exponentialLogRemainder_zero,sub_zero] using h

theorem norm_exponentialLogPrimitive_le_of_re_lower {K : ℝ} (hK : 0 ≤ K)
    {z : ℂ} (hz : -K ≤ z.re) :
    ‖exponentialLogPrimitive z‖ ≤ |Real.log ‖z‖|+Real.pi+Real.exp K*‖z‖ := by
  have hLog : ‖Complex.log z‖ ≤ |Real.log ‖z‖|+Real.pi := by
    calc
      _ ≤ |(Complex.log z).re|+|(Complex.log z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        rw [Complex.log_re,Complex.log_im]
        exact add_le_add_right (Complex.abs_arg_le_pi z) _
  exact (norm_add_le (Complex.log z) (exponentialLogRemainder z)).trans
    (add_le_add hLog (norm_exponentialLogRemainder_le_of_re_lower hK hz))

theorem norm_scaled_exponentialLogPrimitive_le_of_re_lower {δ K : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) {z : ℂ} (hz : -K ≤ δ*z.re) (hNe : z ≠ 0) :
    ‖exponentialLogPrimitive ((δ:ℂ)*z)‖ ≤
      |Real.log δ|+|Real.log ‖z‖|+Real.pi+Real.exp K*(δ*‖z‖) := by
  have hNorm : ‖(δ:ℂ)*z‖=δ*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have hRe : -K ≤ ((δ:ℂ)*z).re := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hz
  have h := norm_exponentialLogPrimitive_le_of_re_lower hK hRe
  rw [hNorm,Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr hNe)] at h
  have hLog := abs_add_le (Real.log δ) (Real.log ‖z‖)
  linarith only [h,hLog]

theorem norm_exponentialArmLogCut_le_global {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    {w v z : ℂ} (hW : -K ≤ δ*(w.re-z.re)) (hV : -K ≤ δ*(v.re-z.re))
    (hWZ : w ≠ z) (hWZStar : w ≠ conj z) (hVZ : v ≠ z) (hVZStar : v ≠ conj z) :
    ‖exponentialArmLogCut δ w v z‖ ≤
      Real.exp (δ*w.re)*(2*|Real.log δ|+|Real.log ‖w-z‖|+|Real.log ‖w-conj z‖|+2*Real.pi+
        Real.exp K*δ*(‖w-z‖+‖w-conj z‖))+
      Real.exp (δ*v.re)*(2*|Real.log δ|+|Real.log ‖v-z‖|+|Real.log ‖v-conj z‖|+2*Real.pi+
        Real.exp K*δ*(‖v-z‖+‖v-conj z‖)) := by
  have hBound (a : ℂ) (ha : -K ≤ δ*(a.re-z.re)) (hAz : a ≠ z) (hAzStar : a ≠ conj z) :
      ‖Complex.exp ((δ:ℂ)*a)*(exponentialLogPrimitive ((δ:ℂ)*(a-z))-
        exponentialLogPrimitive ((δ:ℂ)*(a-conj z)))‖ ≤
      Real.exp (δ*a.re)*(2*|Real.log δ|+|Real.log ‖a-z‖|+|Real.log ‖a-conj z‖|+2*Real.pi+
        Real.exp K*δ*(‖a-z‖+‖a-conj z‖)) := by
    have h₁ := norm_scaled_exponentialLogPrimitive_le_of_re_lower hδ hK
      (by simpa only [Complex.sub_re] using ha : -K ≤ δ*(a-z).re) (sub_ne_zero.mpr hAz)
    have h₂ := norm_scaled_exponentialLogPrimitive_le_of_re_lower hδ hK
      (by simpa only [Complex.sub_re,Complex.conj_re] using ha : -K ≤ δ*(a-conj z).re) (sub_ne_zero.mpr hAzStar)
    rw [norm_mul,Complex.norm_exp]
    have hExp : (((δ:ℂ)*a)).re=δ*a.re := by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [hExp]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  exact (norm_sub_le _ _).trans (add_le_add (hBound w hW hWZ hWZStar) (hBound v hV hVZ hVZStar))

end
end AggarwalHuang
