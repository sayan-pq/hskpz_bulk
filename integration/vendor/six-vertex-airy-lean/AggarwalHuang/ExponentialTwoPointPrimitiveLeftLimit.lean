import AggarwalHuang.DysonArcTwoPolePrimitive
import AggarwalHuang.CurvePrimitiveReflectionLimit

/-! # The entire part of the two-pole primitive loses its reflected left endpoint -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

theorem norm_exponential_twoPoint_dslope_le_far_left {δ : ℝ} (hδ : 0 ≤ δ) {w v z : ℂ}
    (h₁₂ : w ≠ v) (hz : z.re ≤ -(‖w‖+‖v‖+1)) :
    ‖dslope (dslope (fun ζ : ℂ => Complex.exp ((δ:ℂ)*ζ)) w) v z‖ ≤
      1+‖Complex.exp ((δ:ℂ)*w)/(w-v)‖+‖Complex.exp ((δ:ℂ)*v)/(v-w)‖ := by
  let f := fun ζ : ℂ => Complex.exp ((δ:ℂ)*ζ)
  have hDw : 1 ≤ ‖z-w‖ := by
    have hRe : (z-w).re ≤ -1 := by
      simp only [Complex.sub_re]
      linarith only [hz,(abs_le.mp (Complex.abs_re_le_norm w)).1,norm_nonneg v]
    have hAbs : 1 ≤ |(z-w).re| := by rw [abs_of_nonpos (by linarith only [hRe])];linarith only [hRe]
    exact hAbs.trans (Complex.abs_re_le_norm _)
  have hDv : 1 ≤ ‖z-v‖ := by
    have hRe : (z-v).re ≤ -1 := by
      simp only [Complex.sub_re]
      linarith only [hz,(abs_le.mp (Complex.abs_re_le_norm v)).1,norm_nonneg w]
    have hAbs : 1 ≤ |(z-v).re| := by rw [abs_of_nonpos (by linarith only [hRe])];linarith only [hRe]
    exact hAbs.trans (Complex.abs_re_le_norm _)
  have hzw : z ≠ w := sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith only [hDw] : ‖z-w‖ ≠ 0))
  have hzv : z ≠ v := sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith only [hDv] : ‖z-v‖ ≠ 0))
  have hEq : dslope (dslope f w) v z=f z/((z-w)*(z-v))-
      (f w/(w-v))*(z-w)⁻¹-(f v/(v-w))*(z-v)⁻¹ := by
    have h := twoPoint_dslope_decomposition f h₁₂ hzw hzv
    linear_combination -h
  have hF : ‖f z‖ ≤ 1 := by
    dsimp only [f]
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hz₀ : z.re ≤ 0 := by linarith only [hz,norm_nonneg w,norm_nonneg v]
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_nonpos_of_nonneg_of_nonpos hδ hz₀
  have hFirst : ‖f z/((z-w)*(z-v))‖ ≤ 1 := by
    rw [norm_div,norm_mul]
    have hDen : 1 ≤ ‖z-w‖*‖z-v‖ := by
      simpa only [one_mul] using mul_le_mul hDw hDv (by norm_num : (0:ℝ) ≤ 1) (norm_nonneg (z-w))
    exact (div_le_div_of_nonneg_right hF (by positivity)).trans (by
      simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hDen)
  have hSecond : ‖(f w/(w-v))*(z-w)⁻¹‖ ≤ ‖f w/(w-v)‖ := by
    rw [norm_mul,norm_inv,←div_eq_mul_inv]
    exact div_le_self (norm_nonneg _) hDw
  have hThird : ‖(f v/(v-w))*(z-v)⁻¹‖ ≤ ‖f v/(v-w)‖ := by
    rw [norm_mul,norm_inv,←div_eq_mul_inv]
    exact div_le_self (norm_nonneg _) hDv
  rw [hEq]
  exact (norm_sub_le _ _).trans ((add_le_add_right ((norm_sub_le _ _).trans (add_le_add hFirst hSecond)) _).trans
    (add_le_add_left hThird _))

theorem tendsto_exponential_twoPoint_primitive_reflected_left_zero
    {α : Type*} {l : Filter α} {δ : ℝ} (hδ : 0 ≤ δ) {w v : ℂ} (h₁₂ : w ≠ v)
    (Z : α → ℂ) (hReal : Tendsto (fun q => (Z q).re) l atBot)
    (hImag : Tendsto (fun q => (Z q).im) l (𝓝 0)) :
    Tendsto (fun q => twoPointDslopePrimitive (fun ζ : ℂ => Complex.exp ((δ:ℂ)*ζ)) w v (Z q)-
      twoPointDslopePrimitive (fun ζ : ℂ => Complex.exp ((δ:ℂ)*ζ)) w v (conj (Z q))) l (𝓝 0) := by
  let f := fun ζ : ℂ => Complex.exp ((δ:ℂ)*ζ)
  let P := twoPointDslopePrimitive f w v
  let H := dslope (dslope f w) v
  let R := ‖w‖+‖v‖+1
  let M := 1+‖f w/(w-v)‖+‖f v/(v-w)‖
  let Q := fun ζ : ℂ => P (-ζ)
  let Q' := fun ζ : ℂ => -H (-ζ)
  have hf : Differentiable ℂ f := Complex.differentiable_exp.comp (differentiable_id.const_mul (δ:ℂ))
  have hD (ζ : ℂ) (_hζ : ζ ∈ rightRealStrip R 1) : HasDerivAt Q (Q' ζ) ζ := by
    have h := (hasDerivAt_twoPointDslopePrimitive hf w v (-ζ)).comp ζ (hasDerivAt_id ζ).neg
    simpa only [Q,Q',P,H,mul_neg_one] using h
  have hBound (ζ : ℂ) (hζ : ζ ∈ rightRealStrip R 1) : ‖Q' ζ‖ ≤ M := by
    dsimp only [Q']
    rw [norm_neg]
    exact norm_exponential_twoPoint_dslope_le_far_left hδ h₁₂ (by
      change (-ζ).re ≤ -R
      simpa only [Complex.neg_re] using neg_le_neg hζ.1)
  have hRe : ∀ᶠ q in l,R ≤ (0:ℂ).re-(Z q).re := by
    have h := hReal.eventually (eventually_le_atBot (-R))
    filter_upwards [h] with q hq
    simp only [Complex.zero_re]
    linarith only [hq]
  have h := tendsto_primitive_reflection_difference_zero_of_strip_derivative_bound
    (fun _ : α => (0:ℂ)) Z hD hBound (by norm_num : (0:ℝ)<1) tendsto_const_nhds hImag hRe
  simpa only [Q,P,zero_sub,neg_neg] using h

end
end AggarwalHuang
