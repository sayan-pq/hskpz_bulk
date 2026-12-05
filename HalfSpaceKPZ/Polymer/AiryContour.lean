module

public import HalfSpaceKPZ.Polymer.AiryKernelFredholm
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The vertical contour representation of the Airy function -/

public section

open Filter MeasureTheory Real Set Complex
open scoped Topology Interval FourierTransform ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private noncomputable def airyPhase (x : ℝ) (z : ℂ) : ℂ := z^3/3-(x:ℂ)*z

private theorem airyPhase_re (x a v : ℝ) : (airyPhase x ((a:ℂ)+(v:ℂ)*I)).re = a^3/3-a*v^2-x*a := by
  unfold airyPhase
  rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num, Complex.sub_re, Complex.div_ofReal_re]
  simp only [pow_succ,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  simp only [pow_zero,Complex.one_re,Complex.one_im]
  ring

private theorem airyPhase_im (x a v : ℝ) : (airyPhase x ((a:ℂ)+(v:ℂ)*I)).im = (a^2-x)*v-v^3/3 := by
  unfold airyPhase
  rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num, Complex.sub_im, Complex.div_ofReal_im]
  simp only [pow_succ,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  simp only [pow_zero,Complex.one_re,Complex.one_im]
  ring

/-- The unnormalized vertical contour integral with real part `a`. -/
@[expose] noncomputable def airyVerticalIntegral (a x : ℝ) : ℂ :=
  ∫ v : ℝ, Complex.exp ((((a:ℂ)+(v:ℂ)*I)^3)/3-(x:ℂ)*((a:ℂ)+(v:ℂ)*I))

private theorem integrable_airyVertical {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (fun v : ℝ ↦ Complex.exp (airyPhase x ((a:ℂ)+(v:ℂ)*I))) := by
  have hc : Continuous (fun v : ℝ ↦ Complex.exp (airyPhase x ((a:ℂ)+(v:ℂ)*I))) := by
    unfold airyPhase
    fun_prop
  refine ((integrable_exp_neg_mul_sq ha).const_mul (Real.exp (a^3/3-x*a))).mono'
    hc.measurable.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Complex.norm_exp,airyPhase_re,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- The normalized real part of the vertical contour at one is the real
Airy integral used to define the kernel. -/
theorem airyAi_eq_real_vertical (x : ℝ) : airyAi x = (airyVerticalIntegral 1 x).re/(2*π) := by
  change airyAi x = (∫ v : ℝ, Complex.exp (airyPhase x (1+(v:ℂ)*I))).re/(2*π)
  have hRe : (∫ v : ℝ, Complex.exp (airyPhase x (1+(v:ℂ)*I))).re =
      ∫ v : ℝ, (Complex.exp (airyPhase x (1+(v:ℂ)*I))).re :=
    (integral_re (integrable_airyVertical one_pos x)).symm
  rw [hRe]
  have he (v : ℝ) : (Complex.exp (airyPhase x (1+(v:ℂ)*I))).re =
      Real.exp (1/3-x)*airyIntegrand x v := by
    rw [Complex.exp_re]
    have hr := airyPhase_re x 1 v
    have hi := airyPhase_im x 1 v
    simp only [Complex.ofReal_one,one_pow,one_mul,mul_one] at hr hi
    rw [hr,hi,airyIntegrand,← mul_assoc,← Real.exp_add]
    have h : 1/3-v^2-x = 1/3-x+ -v^2 := by ring
    rw [h]
  simp_rw [he,integral_const_mul]
  unfold airyAi
  ring

private theorem tendsto_airy_horizontal (x a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (sgn : ℝ) (hs : sgn^2 = 1) :
    Tendsto (fun n : ℕ ↦ ∫ u in a..b, Complex.exp (airyPhase x ((u:ℂ)+((sgn*(n:ℝ):ℝ):ℂ)*I)))
      atTop (𝓝 0) := by
  let M := b^3/3 + |x| * b
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h := tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ M
    (hn.const_mul_atTop_of_neg (neg_neg_of_pos ha)))
  have hg : Tendsto (fun n : ℕ ↦ Real.exp (M-a*(n:ℝ)^2) * |b-a|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,neg_mul,← sub_eq_add_neg,zero_mul] using h.mul_const |b-a|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu ↦ ?_)
  rw [uIoc_of_le hab] at hu
  rw [Complex.norm_exp,airyPhase_re,mul_pow,hs,one_mul]
  apply Real.exp_le_exp.mpr
  have h₁ : u^3 ≤ b^3 := pow_le_pow_left₀ (ha.le.trans hu.1.le) hu.2 3
  have h₂ : -x*u ≤ |x| * b := (mul_le_mul_of_nonneg_right (neg_le_abs x) (ha.le.trans hu.1.le)).trans
    (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg x))
  dsimp [M]
  linarith [mul_le_mul_of_nonneg_right hu.1.le (sq_nonneg (n:ℝ))]

/-- Moving the Airy contour between two strictly positive real parts
preserves the integral. The horizontal sides of the rectangle vanish by
the uniform Gaussian bound. -/
theorem airyVerticalIntegral_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    airyVerticalIntegral a x = airyVerticalIntegral b x := by
  suffices hmono : ∀ a b, 0 < a → a ≤ b → airyVerticalIntegral a x = airyVerticalIntegral b x from
    (le_total a b).elim (hmono a b ha) (fun hab ↦ (hmono b a hb hab).symm)
  intro a b ha hab
  have hb := ha.trans_le hab
  let f (z : ℂ) := Complex.exp (airyPhase x z)
  have hF : Differentiable ℂ f := by unfold f airyPhase; fun_prop
  let R (n : ℕ) := (n:ℝ)
  have hVert (r : ℝ) (hr : 0 < r) : Tendsto
      (fun n ↦ ∫ v in (-R n)..R n, f ((r:ℂ)+(v:ℂ)*I)) atTop (𝓝 (airyVerticalIntegral r x)) :=
    intervalIntegral_tendsto_integral (integrable_airyVertical hr x)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlo := tendsto_airy_horizontal x a b ha hab (-1) (by norm_num)
  have hhi := tendsto_airy_horizontal x a b ha hab 1 (by norm_num)
  have hlim := ((hlo.sub hhi).add ((continuous_const_smul I).continuousAt.tendsto.comp (hVert b hb))).sub
    ((continuous_const_smul I).continuousAt.tendsto.comp (hVert a ha))
  simp only [neg_mul,one_mul,Function.comp_apply,sub_self,zero_add] at hlim
  have he (n : ℕ) : (∫ u in a..b, f ((u:ℂ)+((-R n:ℝ):ℂ)*I)) -
      (∫ u in a..b, f ((u:ℂ)+(R n:ℂ)*I)) +
      I • (∫ v in (-R n)..R n, f ((b:ℂ)+(v:ℂ)*I)) -
      I • (∫ v in (-R n)..R n, f ((a:ℂ)+(v:ℂ)*I)) = 0 := by
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-R n⟩ ⟨b,R n⟩ hF.differentiableOn
  have hzero : I • airyVerticalIntegral b x-I • airyVerticalIntegral a x = 0 := by
    apply tendsto_nhds_unique hlim
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (he n).symm)
  exact (mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp hzero)).symm

private theorem conj_airyVerticalIntegral (a x : ℝ) : conj (airyVerticalIntegral a x) = airyVerticalIntegral a x := by
  change conj (∫ v : ℝ, Complex.exp (airyPhase x ((a:ℂ)+(v:ℂ)*I))) = _
  rw [← integral_conj]
  have h (v : ℝ) : conj (Complex.exp (airyPhase x ((a:ℂ)+(v:ℂ)*I))) =
      Complex.exp (airyPhase x ((a:ℂ)+((-v:ℝ):ℂ)*I)) := by
    rw [← Complex.exp_conj]
    unfold airyPhase
    push_cast
    simp only [map_sub,map_div₀,map_pow,map_add,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
    ring_nf
  simp_rw [h]
  change (∫ v : ℝ, Complex.exp (airyPhase x ((a:ℂ)+((-v:ℝ):ℂ)*I))) =
    ∫ v : ℝ, Complex.exp (airyPhase x ((a:ℂ)+(v:ℂ)*I))
  simpa using Measure.integral_comp_mul_left
    (fun v : ℝ ↦ Complex.exp (airyPhase x ((a:ℂ)+(v:ℂ)*I))) (-1)

/-- The Gaussian-regularized Airy multiplier for the Fourier normalization
`exp (-2πiξx)`. -/
noncomputable def airyFourierMultiplier (a ξ : ℝ) : ℂ :=
  Complex.exp (airyPhase 0 ((a:ℂ)+((2*π*ξ:ℝ):ℂ)*I))

theorem norm_airyFourierMultiplier (a ξ : ℝ) :
    ‖airyFourierMultiplier a ξ‖ = Real.exp (a^3/3) * Real.exp (-a*(2*π*ξ)^2) := by
  unfold airyFourierMultiplier
  rw [Complex.norm_exp,airyPhase_re,zero_mul,sub_zero,← Real.exp_add,sub_eq_add_neg,neg_mul]

theorem continuous_airyFourierMultiplier (a : ℝ) : Continuous (airyFourierMultiplier a) := by
  unfold airyFourierMultiplier airyPhase
  fun_prop

theorem continuous_airyFourierMultiplier_height (ξ : ℝ) :
    Continuous (fun a ↦ airyFourierMultiplier a ξ) := by
  unfold airyFourierMultiplier airyPhase
  fun_prop

/-- Shifting the real part of the contour gives an exact regularized Fourier
formula, with the standard `2π` factor from the change of variables. -/
theorem ofReal_airyAi_eq_fourier {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (airyAi x : ℂ) = (Real.exp (-a*x):ℂ) * 𝓕 (airyFourierMultiplier a) x := by
  have hav : ((airyVerticalIntegral a x).re : ℂ) = airyVerticalIntegral a x :=
    Complex.conj_eq_iff_re.mp (conj_airyVerticalIntegral a x)
  rw [airyAi_eq_real_vertical,← airyVerticalIntegral_eq_of_pos ha one_pos x,Complex.ofReal_div,hav,
    Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
  have he (ξ : ℝ) :
      (Real.exp (-a*x):ℂ) * (Complex.exp (↑(-2*π*ξ*x)*I) • airyFourierMultiplier a ξ) =
        Complex.exp (airyPhase x ((a:ℂ)+((2*π*ξ:ℝ):ℂ)*I)) := by
    rw [smul_eq_mul,airyFourierMultiplier,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
    congr 1
    unfold airyPhase
    push_cast
    ring
  simp_rw [he]
  have hScale := Measure.integral_comp_mul_left
    (fun v : ℝ ↦ Complex.exp (airyPhase x ((a:ℂ)+(v:ℂ)*I))) (2*π)
  rw [abs_of_nonneg (inv_nonneg.mpr (by positivity)),Complex.real_smul,Complex.ofReal_inv] at hScale
  rw [hScale,div_eq_inv_mul]
  rfl

end HalfSpaceKPZ.Polymer
