import AggarwalHuang.CurveRationalTwoPoleArm
import AggarwalHuang.WeightedReflectedResolventBound
import AggarwalHuang.DysonWeightedVerticalAscentCap

/-! # Remote reflected endpoint logarithms with both real-end branch conventions -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem complex_log_neg_difference_of_same_im_sign {a b : ℂ}
    (hSign : (0 < a.im ∧ 0 < b.im) ∨ (a.im < 0 ∧ b.im < 0)) :
    Complex.log (-a)-Complex.log (-b)=Complex.log a-Complex.log b := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.log_re,norm_neg]
  · simp only [Complex.sub_im,Complex.log_im]
    rcases hSign with hPos|hNeg
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hPos.1,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos hPos.2]
      ring
    · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hNeg.1,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg hNeg.2]
      ring

theorem norm_reflected_remote_log_difference_le_left {R : ℝ} (hR : 0 < R)
    {v z : ℂ} (hGap : R ≤ v.re-z.re) :
    ‖Complex.log (v-z)-Complex.log (v-conj z)‖ ≤ 2*|z.im|/R := by
  have h := norm_complex_log_difference_le_of_re_ge hR
    (by simpa only [Complex.sub_re] using hGap : R ≤ (v-z).re)
    (by simpa only [Complex.sub_re,Complex.conj_re] using hGap : R ≤ (v-conj z).re)
  have hNum : (v-z)-(v-conj z)= -(z-conj z) := by ring
  simpa only [hNum,norm_neg,norm_sub_conj_eq_two_mul_abs_im] using h

theorem norm_reflected_remote_log_difference_le_right {R : ℝ} (hR : 0 < R)
    {v z : ℂ} (hGap : R ≤ z.re-v.re) (hHeight : |z.im| < |v.im|) :
    ‖Complex.log (v-z)-Complex.log (v-conj z)‖ ≤ 2*|z.im|/R := by
  have hSign : (0 < (v-z).im ∧ 0 < (v-conj z).im) ∨
      ((v-z).im < 0 ∧ (v-conj z).im < 0) := by
    simp only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add]
    by_cases hv : 0 ≤ v.im
    · rw [abs_of_nonneg hv] at hHeight
      left
      constructor <;> linarith only [hHeight,le_abs_self z.im,neg_le_abs z.im]
    · rw [abs_of_neg (lt_of_not_ge hv)] at hHeight
      right
      constructor <;> linarith only [hHeight,le_abs_self z.im,neg_le_abs z.im]
  have hEq := complex_log_neg_difference_of_same_im_sign hSign
  have h := norm_complex_log_difference_le_of_re_ge hR
    (by simpa only [Complex.neg_re,Complex.sub_re,neg_sub] using hGap : R ≤ (-(v-z)).re)
    (by simpa only [Complex.neg_re,Complex.sub_re,Complex.conj_re,neg_sub] using hGap : R ≤ (-(v-conj z)).re)
  rw [hEq] at h
  have hNum : -(v-z)-(-(v-conj z))=z-conj z := by ring
  simpa only [hNum,norm_sub_conj_eq_two_mul_abs_im] using h

theorem tendsto_reflected_remote_log_difference_of_real_height_ends
    {α : Type*} {l : Filter α} (Z : α → ℂ)
    (hReal : Tendsto (fun q => |(Z q).re|) l atTop)
    (hHeight : Tendsto (fun q => (Z q).im) l (𝓝 0)) (v : ℂ) (hv : v.im ≠ 0) :
    Tendsto (fun q => Complex.log (v-Z q)-Complex.log (v-conj (Z q))) l (𝓝 0) := by
  have hAbs : Tendsto (fun q => |(Z q).im|) l (𝓝 0) := by
    simpa only [abs_zero] using hHeight.abs
  have hBound : ∀ᶠ q in l,
      ‖Complex.log (v-Z q)-Complex.log (v-conj (Z q))‖ ≤ 2*|(Z q).im| := by
    filter_upwards [hReal.eventually_ge_atTop (|v.re|+1),hAbs.eventually_lt_const (abs_pos.mpr hv)]
      with q hFar hH
    by_cases hLeft : (Z q).re ≤ 0
    · rw [abs_of_nonpos hLeft] at hFar
      have hGap : (1:ℝ) ≤ v.re-(Z q).re := by linarith only [hFar,neg_le_abs v.re]
      simpa only [div_one] using norm_reflected_remote_log_difference_le_left (by norm_num : (0:ℝ)<1) hGap
    · have hRight := (lt_of_not_ge hLeft).le
      rw [abs_of_nonneg hRight] at hFar
      have hGap : (1:ℝ) ≤ (Z q).re-v.re := by linarith only [hFar,le_abs_self v.re]
      simpa only [div_one] using norm_reflected_remote_log_difference_le_right
        (by norm_num : (0:ℝ)<1) hGap hH
  apply squeeze_zero_norm' hBound
  simpa only [mul_zero] using hAbs.const_mul 2

theorem tendsto_reflected_remote_log_difference_of_ascent_phase {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (offset : ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    (v : ℂ) (hv : v.im ≠ 0) :
    Tendsto (fun q => Complex.log (v-Z q)-Complex.log (v-conj (Z q))) atTop (𝓝 0) := by
  exact tendsto_reflected_remote_log_difference_of_real_height_ends Z
    (tendsto_abs_re_shifted_ascent_atTop x ht E offset Z hUpper hPhase)
    (tendsto_shifted_dyson_ascent_height_zero x ht E offset Z hUpper hPhase) v hv

end
end AggarwalHuang
