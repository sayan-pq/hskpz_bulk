import AggarwalHuang.VerticalGraphDoublePole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The genuine one-dimensional two-pole Cauchy bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

theorem integral_cauchy_shift_le {R a b c : ℝ} (hR : 0 < R) :
    (∫ u in a..b,(R^2+(u-c)^2)⁻¹) ≤ Real.pi/R := by
  have hD (u : ℝ) : HasDerivAt (fun u : ℝ => Real.arctan ((u-c)/R)/R)
      ((R^2+(u-c)^2)⁻¹) u := by
    have h := ((Real.hasDerivAt_arctan ((u-c)/R)).comp u
      (((hasDerivAt_id u).sub_const c).div_const R)).div_const R
    convert h using 1
    · rfl
    · field_simp [hR.ne',show R^2+(u-c)^2 ≠ 0 by positivity]
  have hI : IntervalIntegrable (fun u : ℝ => (R^2+(u-c)^2)⁻¹) volume a b := by
    apply Continuous.intervalIntegrable
    apply (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀
    intro u
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)).ne'
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u) hI
  rw [hEq]
  have hRange₁ := Real.arctan_lt_pi_div_two ((b-c)/R)
  have hRange₂ := Real.neg_pi_div_two_lt_arctan ((a-c)/R)
  apply (le_div_iff₀ hR).mpr
  field_simp [hR.ne']
  linarith only [hRange₁,hRange₂]

theorem inv_norm_vertical_product_le_cauchy_sum {R c u : ℝ} (hR : 0 < R) {w v : ℂ}
    (hw : R ≤ w.re-c) (hv : R ≤ v.re-c) :
    1/(‖w-verticalLinePoint c u‖*‖v-verticalLinePoint c u‖) ≤
      ((R^2+(u-w.im)^2)⁻¹+(R^2+(u-v.im)^2)⁻¹)/2 := by
  have hNorm (z : ℂ) (hz : R ≤ z.re-c) :
      0 < ‖z-verticalLinePoint c u‖ ∧ R^2+(u-z.im)^2 ≤ ‖z-verticalLinePoint c u‖^2 := by
    have hEq : ‖z-verticalLinePoint c u‖^2=(z.re-c)^2+(z.im-u)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,verticalLinePoint_re,verticalLinePoint_im]
      ring
    have hSq : R^2 ≤ (z.re-c)^2 := (sq_le_sq₀ hR.le (hR.le.trans hz)).mpr hz
    have hLower : R^2+(u-z.im)^2 ≤ ‖z-verticalLinePoint c u‖^2 := by
      rw [hEq]
      nlinarith only [hSq]
    refine ⟨?_,hLower⟩
    by_contra h
    have hZero : ‖z-verticalLinePoint c u‖=0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    rw [hZero] at hLower
    nlinarith only [hLower,sq_pos_of_pos hR,sq_nonneg (u-z.im)]
  obtain ⟨hW,hWSq⟩ := hNorm w hw
  obtain ⟨hV,hVSq⟩ := hNorm v hv
  have hAM : 1/(‖w-verticalLinePoint c u‖*‖v-verticalLinePoint c u‖) ≤
      ((‖w-verticalLinePoint c u‖^2)⁻¹+(‖v-verticalLinePoint c u‖^2)⁻¹)/2 := by
    field_simp [hW.ne',hV.ne']
    nlinarith only [sq_nonneg (‖w-verticalLinePoint c u‖-‖v-verticalLinePoint c u‖)]
  exact hAM.trans (div_le_div_of_nonneg_right (add_le_add
    (inv_anti₀ (by positivity) hWSq) (inv_anti₀ (by positivity) hVSq)) (by norm_num))

theorem norm_integral_vertical_exponential_twoPole_le {R c a b δ : ℝ}
    (hR : 0 < R) (hab : a ≤ b) (w v : ℂ)
    (hw : R ≤ w.re-c) (hv : R ≤ v.re-c) :
    ‖∫ u in a..b,I*(Complex.exp ((δ:ℂ)*verticalLinePoint c u)/
      ((w-verticalLinePoint c u)*(v-verticalLinePoint c u)))‖ ≤
        Real.pi*Real.exp (δ*c)/R := by
  let F := fun u : ℝ => I*(Complex.exp ((δ:ℂ)*verticalLinePoint c u)/
    ((w-verticalLinePoint c u)*(v-verticalLinePoint c u)))
  let M := fun u : ℝ => Real.exp (δ*c)*
    (((R^2+(u-w.im)^2)⁻¹+(R^2+(u-v.im)^2)⁻¹)/2)
  have hOff (z : ℂ) (hz : R ≤ z.re-c) (u : ℝ) : z-verticalLinePoint c u ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [Complex.sub_re,verticalLinePoint_re,Complex.zero_re] at hRe
    linarith only [hRe,hz,hR]
  have hFC : Continuous F := by
    apply continuous_const.mul
    apply (Complex.continuous_exp.comp (continuous_const.mul (by unfold verticalLinePoint;fun_prop))).div
      (((continuous_const.sub (by unfold verticalLinePoint;fun_prop)).mul
        (continuous_const.sub (by unfold verticalLinePoint;fun_prop))))
    intro u
    exact mul_ne_zero (hOff w hw u) (hOff v hv u)
  have hMC : Continuous M := by
    apply continuous_const.mul
    apply Continuous.div_const
    apply Continuous.add
    · apply (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀
      intro u; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)).ne'
    · apply (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀
      intro u; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)).ne'
  have hBound (u : ℝ) : ‖F u‖ ≤ M u := by
    have hExp : ‖Complex.exp ((δ:ℂ)*verticalLinePoint c u)‖=Real.exp (δ*c) := by
      rw [Complex.norm_exp]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,verticalLinePoint_re,zero_mul,sub_zero]
    dsimp only [F,M]
    rw [norm_mul,Complex.norm_I,one_mul,norm_div,norm_mul,hExp]
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left
      (inv_norm_vertical_product_le_cauchy_sum hR hw hv) (Real.exp_nonneg (δ*c))
  calc
    _ ≤ ∫ u in a..b,‖F u‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ u in a..b,M u := intervalIntegral.integral_mono_on hab
      (hFC.norm.intervalIntegrable a b) (hMC.intervalIntegrable a b) (fun u _ => hBound u)
    _ = Real.exp (δ*c)*((∫ u in a..b,(R^2+(u-w.im)^2)⁻¹)+
        (∫ u in a..b,(R^2+(u-v.im)^2)⁻¹))/2 := by
      dsimp only [M]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
        intervalIntegral.integral_add]
      · ring
      · apply Continuous.intervalIntegrable
        exact (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀ (by intro u; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)).ne')
      · apply Continuous.intervalIntegrable
        exact (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀ (by intro u; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _)).ne')
    _ ≤ _ := by
      have h₁ := integral_cauchy_shift_le (a:=a) (b:=b) (c:=w.im) hR
      have h₂ := integral_cauchy_shift_le (a:=a) (b:=b) (c:=v.im) hR
      have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Real.exp_nonneg (δ*c))
      exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end AggarwalHuang
