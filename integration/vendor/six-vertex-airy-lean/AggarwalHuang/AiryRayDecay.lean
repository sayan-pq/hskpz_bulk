import SixVertexJams.AiryDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Decay of the Airy integrand on the outgoing rays
-/

namespace AggarwalHuang

open Complex MeasureTheory Set SixVertexJams.Airy
open scoped Topology

noncomputable section

def airyUpperRaySlope : ℂ := 1+I*((Real.sqrt 3:ℝ):ℂ)

theorem norm_airyUpperRaySlope : ‖airyUpperRaySlope‖ = 2 := by
  have h : ‖airyUpperRaySlope‖^2 = (2:ℝ)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [airyUpperRaySlope,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h

theorem differentiable_airyEntire (x : ℝ) : Differentiable ℂ (airyEntire x) := by
  unfold airyEntire
  fun_prop

theorem norm_airyEntire_upperRay (x s : ℝ) :
    ‖airyEntire x (airyUpperRaySlope*(s:ℂ))‖ = Real.exp (-(8/3:ℝ)*s^3-x*s) := by
  have hThree : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [airyEntire,Complex.norm_exp]
  congr 1
  simp only [airyUpperRaySlope,pow_succ,pow_zero,one_mul,Complex.sub_re,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,
    zero_add,add_zero,sub_zero]
  linear_combination -s^3*hThree

theorem integrableOn_airyEntire_upperRay (x : ℝ) :
    IntegrableOn (fun s : ℝ => airyEntire x (airyUpperRaySlope*(s:ℂ))) (Ioi 0) := by
  let f (s : ℝ) := airyEntire x (airyUpperRaySlope*(s:ℂ))
  let D := max 1 |x|
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hCont : Continuous f :=
    (differentiable_airyEntire x).continuous.comp (continuous_const.mul Complex.continuous_ofReal)
  have hMid : IntegrableOn f (Icc 0 D) := hCont.continuousOn.integrableOn_compact isCompact_Icc
  have hTail : IntegrableOn f (Ici D) := by
    let μ := (volume : Measure ℝ).restrict (Ici D)
    change Integrable f μ
    have hDom : Integrable (fun s : ℝ => Real.exp (-1*s^2)) μ :=
      (integrable_exp_neg_mul_sq (b := (1:ℝ)) one_pos).integrableOn
    refine hDom.mono' hCont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with s hs
    have h1 : 1 ≤ s := (le_max_left _ _).trans hs
    have h2 : |x| ≤ s := (le_max_right _ _).trans hs
    rw [show ‖f s‖ = _ from norm_airyEntire_upperRay x s,Real.exp_le_exp]
    have h3 : 0 ≤ (s-1)*s^2 := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)
    have h4 : 0 ≤ (x+s)*s := mul_nonneg (by linarith [neg_abs_le x]) (by linarith)
    nlinarith only [h3,h4,sq_nonneg s]
  refine (hMid.union hTail).mono_set ?_
  intro s hs
  by_cases h : s ≤ D
  · exact Or.inl ⟨hs.le,h⟩
  · exact Or.inr (le_of_not_ge h)

theorem norm_airyEntire_upperCap_le (x U s : ℝ) (hU : max 1 |x| ≤ U)
    (hs : s ∈ Icc (1:ℝ) U) :
    ‖airyEntire x ((s:ℂ)+I*((Real.sqrt 3*U:ℝ):ℂ))‖ ≤ Real.exp (-U^2) := by
  have hThree : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hRe :
      ( ( ((1/3:ℝ):ℂ)*((s:ℂ)+I*((Real.sqrt 3*U:ℝ):ℂ))^3 ) -
        (x:ℂ)*((s:ℂ)+I*((Real.sqrt 3*U:ℝ):ℂ))).re = s*(s^2/3-3*U^2-x) := by
    simp only [pow_succ,pow_zero,one_mul,Complex.sub_re,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero]
    linear_combination -s*U^2*hThree
  rw [airyEntire,Complex.norm_exp,hRe,Real.exp_le_exp]
  have hU₁ : 1 ≤ U := (le_max_left _ _).trans hU
  have hUx : |x| ≤ U := (le_max_right _ _).trans hU
  have hUU : U ≤ U^2 := by nlinarith [mul_nonneg (show 0 ≤ U by linarith) (sub_nonneg.mpr hU₁)]
  have hSq : s^2 ≤ U^2 := pow_le_pow_left₀ (by linarith [hs.1]) hs.2 _
  have hNeg : s^2/3-3*U^2-x ≤ -U^2 := by linarith [neg_abs_le x]
  calc
    _ ≤ s*(-U^2) := mul_le_mul_of_nonneg_left hNeg (zero_le_one.trans hs.1)
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonpos_right hs.1 (neg_nonpos.mpr (sq_nonneg U))

end

end AggarwalHuang
