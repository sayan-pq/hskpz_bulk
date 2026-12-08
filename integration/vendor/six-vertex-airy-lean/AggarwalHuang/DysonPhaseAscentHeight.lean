import AggarwalHuang.DysonPhaseAscentEnds

/-!
# The upper ascent ends approach the real axis

The exact imaginary phase is a quadratic linear-height term plus the
source arguments in the interval from zero to pi. On either real end
this bounds the height by a fixed constant divided by the real distance,
so the actual upper contour approaches the real axis at infinity.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem im_finiteDysonPhase_eq_linear_height_add_args {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (w : ℂ) :
    (finiteDysonPhase t E x w).im=(w.re-E)*w.im/t+∑ i,Complex.arg (w-(x i:ℂ)) := by
  have hSum : (∑ i,Complex.log (w-(x i:ℂ))).im=∑ i,Complex.arg (w-(x i:ℂ)) := by
    change Complex.imCLM (∑ i,Complex.log (w-(x i:ℂ)))=_
    rw [map_sum]
    simp only [Complex.imCLM_apply,Complex.log_im]
  unfold finiteDysonPhase
  rw [Complex.add_im,Complex.div_ofReal_im,hSum]
  simp only [pow_two,Complex.mul_im,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
    Complex.ofReal_im,sub_zero]
  ring

theorem im_le_time_mul_phase_im_div_re_sub_right {n : ℕ}
    (x : Fin n → ℝ) {t E θ : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 ≤ w.im)
    (hRight : E < w.re) (hPhase : (finiteDysonPhase t E x w).im=θ) :
    w.im ≤ t*θ/(w.re-E) := by
  have hArgs : 0 ≤ ∑ i,Complex.arg (w-(x i:ℂ)) := by
    apply Finset.sum_nonneg
    intro i _
    apply Complex.arg_nonneg_iff.mpr
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw
  have hEq := im_finiteDysonPhase_eq_linear_height_add_args x t E w
  rw [hPhase] at hEq
  have hMul := (div_le_iff₀ ht).mp
    (show (w.re-E)*w.im/t ≤ θ by linarith only [hArgs,hEq])
  apply (le_div_iff₀ (sub_pos.mpr hRight)).mpr
  nlinarith only [hMul]

theorem im_le_time_mul_count_pi_sub_phase_im_div_sub_re_left {n : ℕ}
    (x : Fin n → ℝ) {t E θ : ℝ} (ht : 0 < t) {w : ℂ}
    (hLeft : w.re < E) (hPhase : (finiteDysonPhase t E x w).im=θ) :
    w.im ≤ t*((n:ℝ)*Real.pi-θ)/(E-w.re) := by
  have hArgs : (∑ i,Complex.arg (w-(x i:ℂ))) ≤ (n:ℝ)*Real.pi := by
    calc
      _ ≤ ∑ _i : Fin n,Real.pi := Finset.sum_le_sum fun i _ => Complex.arg_le_pi _
      _ = _ := by simp [nsmul_eq_mul]
  have hEq := im_finiteDysonPhase_eq_linear_height_add_args x t E w
  rw [hPhase] at hEq
  have hMul := (le_div_iff₀ ht).mp
    (show θ-(n:ℝ)*Real.pi ≤ (w.re-E)*w.im/t by linarith only [hArgs,hEq])
  apply (le_div_iff₀ (sub_pos.mpr hLeft)).mpr
  nlinarith only [hMul]

theorem tendsto_im_zero_of_phase_im_fixed_and_re_atTop
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E θ : ℝ) (W : α → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=θ)
    (hRe : Tendsto (fun q => (W q).re) l atTop) :
    Tendsto (fun q => (W q).im) l (𝓝 0) := by
  have hDen : Tendsto (fun q => (W q).re-E) l atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [hRe.eventually_ge_atTop (B+E)] with q hq
    linarith only [hq]
  have hBound : ∀ᶠ q in l,(W q).im ≤ t*θ/((W q).re-E) := by
    filter_upwards [hUpper,hPhase,hRe.eventually_ge_atTop (E+1)] with q hq hP hR
    exact im_le_time_mul_phase_im_div_re_sub_right x ht hq (by linarith only [hR]) hP
  have hLimit : Tendsto (fun q => t*θ/((W q).re-E)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hDen).const_mul (t*θ)
  exact squeeze_zero' hUpper hBound hLimit

theorem tendsto_im_zero_of_phase_im_fixed_and_re_atBot
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E θ : ℝ) (W : α → ℂ) (hUpper : ∀ᶠ q in l,0 ≤ (W q).im)
    (hPhase : ∀ᶠ q in l,(finiteDysonPhase t E x (W q)).im=θ)
    (hRe : Tendsto (fun q => (W q).re) l atBot) :
    Tendsto (fun q => (W q).im) l (𝓝 0) := by
  have hDen : Tendsto (fun q => E-(W q).re) l atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_atBot.mp hRe) (E-B)] with q hq
    linarith only [hq]
  have hBound : ∀ᶠ q in l,(W q).im ≤ t*((n:ℝ)*Real.pi-θ)/(E-(W q).re) := by
    filter_upwards [hPhase,(tendsto_atBot.mp hRe) (E-1)] with q hP hR
    exact im_le_time_mul_count_pi_sub_phase_im_div_sub_re_left x ht (by linarith only [hR]) hP
  have hLimit : Tendsto (fun q => t*((n:ℝ)*Real.pi-θ)/(E-(W q).re)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hDen).const_mul (t*((n:ℝ)*Real.pi-θ))
  exact squeeze_zero' hUpper hBound hLimit

end
end AggarwalHuang
