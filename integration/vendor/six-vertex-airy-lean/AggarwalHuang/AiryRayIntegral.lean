import AggarwalHuang.AiryRayDecay
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Deforming the Airy line to a ray
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Metric Set SixVertexJams.Airy
open scoped ComplexConjugate Topology

noncomputable section

private theorem intervalIntegral_airyAffine_eq_primitive (x : ℝ) (A B : ℂ)
    {a b : ℝ} (hab : a ≤ b) (F : ℂ → ℂ)
    (hF : ∀ u ∈ Icc a b, HasDerivAt F (airyEntire x (A+B*(u:ℂ))) (A+B*(u:ℂ))) :
    (∫ u in a..b, B*airyEntire x (A+B*(u:ℂ))) =
      F (A+B*(b:ℂ))-F (A+B*(a:ℂ)) := by
  have hD (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (fun y : ℝ => F (A+B*(y:ℂ))) (B*airyEntire x (A+B*(u:ℂ))) u := by
    have h := (((hasDerivAt_id u).ofReal_comp).const_mul B).const_add A
    simpa only [one_mul,mul_one,ofReal_one,smul_eq_mul,Function.comp_def,id_eq] using (hF u hu).scomp u h
  have hI : IntervalIntegrable (fun u : ℝ => B*airyEntire x (A+B*(u:ℂ))) volume a b := by
    have hc : Continuous (airyEntire x) := (differentiable_airyEntire x).continuous
    exact (show Continuous (fun u : ℝ => B*airyEntire x (A+B*(u:ℂ))) by fun_prop).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun u hu => (hD u hu).continuousAt.continuousWithinAt)
    (fun u hu => hD u (Ioo_subset_Icc_self hu)) hI

theorem intervalIntegral_airyUpperRay_eq_vertical_and_cap (x U : ℝ) (hU : 1 ≤ U) :
    let H := Real.sqrt 3*U
    (∫ u in 0..U, airyUpperRaySlope*airyEntire x (airyUpperRaySlope*(u:ℂ))) =
      (∫ u : ℝ in 0..1, airyEntire x (u:ℂ)) +
      I*(∫ u in 0..H, airyVertical x 1 u) +
      ∫ u in 1..U, airyEntire x ((u:ℂ)+I*(H:ℂ)) := by
  intro H
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hH : 0 ≤ H := mul_nonneg (Real.sqrt_nonneg _) hU₀
  let R := 2*U+H+2
  obtain ⟨F,hF⟩ :=
    ((differentiable_airyEntire x).differentiableOn :
      DifferentiableOn ℂ (airyEntire x) (ball 0 R)).isExactOn_ball
  have hF' (A B : ℂ) {a b : ℝ} (hab : a ≤ b)
      (hBound : ∀ u ∈ Icc a b, ‖A+B*(u:ℂ)‖ < R) :
      (∫ u in a..b, B*airyEntire x (A+B*(u:ℂ))) =
        F (A+B*(b:ℂ))-F (A+B*(a:ℂ)) := by
    apply intervalIntegral_airyAffine_eq_primitive x A B hab F
    intro u hu
    apply hF
    rw [mem_ball,dist_zero_right]
    exact hBound u hu
  have hRay := hF' 0 airyUpperRaySlope hU₀ (fun u hu => by
    rw [zero_add,norm_mul,norm_airyUpperRaySlope,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
    dsimp [R]
    linarith [hu.2])
  have hReal := hF' 0 1 (by norm_num : (0:ℝ) ≤ 1) (fun u hu => by
    rw [one_mul,zero_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
    dsimp [R]
    linarith [hu.2])
  have hVert := hF' 1 I hH (fun u hu => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_one,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
    dsimp [R]
    linarith [hu.2])
  have hCap := hF' (I*(H:ℂ)) 1 hU (fun u hu => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [one_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hH,abs_of_nonneg (zero_le_one.trans hu.1)]
    dsimp [R]
    linarith [hu.2])
  have hEnd : airyUpperRaySlope*(U:ℂ) = (U:ℂ)+I*(H:ℂ) := by
    dsimp [airyUpperRaySlope,H]
    push_cast
    ring
  simp only [zero_add,mul_zero,add_zero,ofReal_zero,hEnd] at hRay
  simp only [one_mul,zero_add,mul_zero,add_zero,ofReal_zero,ofReal_one] at hReal
  rw [intervalIntegral.integral_const_mul] at hVert
  have hComm (u : ℝ) : airyEntire x (1+I*(u:ℂ)) = airyVertical x 1 u := by
    simp only [airyVertical,ofReal_one,mul_comm I]
  simp only [hComm,ofReal_zero,mul_zero,add_zero] at hVert
  simp only [one_mul,ofReal_one,add_comm (I*(H:ℂ))] at hCap
  linear_combination hRay-hReal-hVert-hCap

theorem integral_airyUpperRay_eq_vertical_half (x : ℝ) :
    (∫ u in Ioi (0:ℝ), airyUpperRaySlope*airyEntire x (airyUpperRaySlope*(u:ℂ))) =
      (∫ u : ℝ in 0..1, airyEntire x (u:ℂ)) +
      I*(∫ u in Ioi (0:ℝ), airyVertical x 1 u) := by
  let U (n : ℕ) : ℝ := (n:ℝ)+1
  let H (n : ℕ) : ℝ := Real.sqrt 3*U n
  have hU : Tendsto U atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hH : Tendsto H atTop atTop := hU.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num))
  have hRay := intervalIntegral_tendsto_integral_Ioi 0
    ((integrableOn_airyEntire_upperRay x).const_mul airyUpperRaySlope) hU
  have hVert := (intervalIntegral_tendsto_integral_Ioi 0
    (integrable_airyVertical x one_pos).integrableOn hH).const_mul I
  have hCap : Tendsto (fun n => ∫ u in 1..U n, airyEntire x ((u:ℂ)+I*(H n:ℂ))) atTop (𝓝 0) := by
    have hDom := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0:ℝ)<1) 1)
    rw [cocompact_eq_atBot_atTop] at hDom
    have hNear := hU.eventually (eventually_ge_atTop (max 1 |x|))
    have hBound : Tendsto (fun n => U n*Real.exp (-(U n)^2)) atTop (𝓝 0) := by
      refine ((hDom.mono_left le_sup_right).comp hU).congr ?_
      intro n
      simp only [Function.comp_def,Real.rpow_one,neg_one_mul]
      rw [abs_of_nonneg (by dsimp [U]; positivity)]
    apply squeeze_zero_norm' ?_ hBound
    filter_upwards [hNear] with n hn
    have hN : 1 ≤ U n := (le_max_left _ _).trans hn
    have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1:ℝ)) (b := U n)
      (fun u hu => norm_airyEntire_upperCap_le x (U n) u hn
        (by simpa only [uIcc_of_le hN] using uIoc_subset_uIcc hu))
    refine hNorm.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hN)]
    linarith [mul_nonneg (Real.exp_nonneg (-(U n)^2)) (show (0:ℝ) ≤ 1 by norm_num)]
  have hGround : Tendsto (fun _ : ℕ => ∫ u : ℝ in 0..1, airyEntire x (u:ℂ)) atTop
      (𝓝 (∫ u : ℝ in 0..1, airyEntire x (u:ℂ))) := tendsto_const_nhds
  have hSum := (hGround.add hVert).add hCap
  have hEq : ∀ n : ℕ, (∫ u in 0..U n, airyUpperRaySlope*airyEntire x (airyUpperRaySlope*(u:ℂ))) =
      (∫ u : ℝ in 0..1, airyEntire x (u:ℂ)) +
        I*(∫ u in 0..H n, airyVertical x 1 u) +
        ∫ u in 1..U n, airyEntire x ((u:ℂ)+I*(H n:ℂ)) :=
    fun n => intervalIntegral_airyUpperRay_eq_vertical_and_cap x (U n)
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
  simpa only [add_zero] using tendsto_nhds_unique hRay (hSum.congr (fun n => (hEq n).symm))

theorem airyEntire_conj (x : ℝ) (z : ℂ) : airyEntire x (conj z) = conj (airyEntire x z) := by
  unfold airyEntire
  rw [← Complex.exp_conj]
  simp only [map_sub,map_mul,map_pow,conj_ofReal]

theorem airyVertical_neg_conj (x c u : ℝ) :
    airyVertical x c (-u) = conj (airyVertical x c u) := by
  unfold airyVertical
  rw [← airyEntire_conj]
  simp only [map_add,map_mul,conj_ofReal,conj_I,ofReal_neg,neg_mul,mul_neg]

theorem integral_airyUpperRay_im (x : ℝ) :
    (∫ u in Ioi (0:ℝ), airyUpperRaySlope*airyEntire x (airyUpperRaySlope*(u:ℂ))).im =
      Real.pi*ai x := by
  have hGround (u : ℝ) : airyEntire x (u:ℂ) = (Real.exp (u^3/3-x*u):ℂ) := by
    unfold airyEntire
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hGroundIm : (∫ u : ℝ in 0..1, airyEntire x (u:ℂ)).im = 0 := by
    simp_rw [hGround]
    rw [intervalIntegral.integral_ofReal]
    exact Complex.ofReal_im _
  let f (u : ℝ) := (airyVertical x 1 u).re
  have hF : Integrable f := Complex.reCLM.integrable_comp (integrable_airyVertical x one_pos)
  have hSym (u : ℝ) : f (-u) = f u := by
    simp only [f,airyVertical_neg_conj,conj_re]
  have hHalf : (∫ u in Iic (0:ℝ), f u) = ∫ u in Ioi (0:ℝ), f u := by
    have h := integral_comp_neg_Iic 0 f
    simpa only [hSym,neg_zero] using h
  have hFull := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) hF.integrableOn hF.integrableOn
  rw [hHalf] at hFull
  have hRe : (∫ u in Ioi (0:ℝ), airyVertical x 1 u).re = ∫ u in Ioi (0:ℝ), f u :=
    (integral_re (integrable_airyVertical x one_pos).integrableOn).symm
  rw [integral_airyUpperRay_eq_vertical_half,Complex.add_im,hGroundIm,zero_add,
    Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,hRe]
  have hReFull : (∫ u : ℝ, airyVertical x 1 u).re = ∫ u, f u :=
    (integral_re (integrable_airyVertical x one_pos)).symm
  rw [ai,hReFull,← hFull]
  field_simp [Real.pi_ne_zero]
  ring

set_option maxHeartbeats 1000000 in
theorem integral_airyRays_eq_ai (x : ℝ) :
    (∫ u in Ioi (0:ℝ), airyUpperRaySlope*airyEntire x (airyUpperRaySlope*(u:ℂ))) -
      (∫ u in Ioi (0:ℝ), (conj airyUpperRaySlope)*airyEntire x ((conj airyUpperRaySlope)*(u:ℂ))) =
      (2*Real.pi*I:ℂ)*(ai x:ℂ) := by
  let Z := ∫ u in Ioi (0:ℝ), airyUpperRaySlope*airyEntire x (airyUpperRaySlope*(u:ℂ))
  have hC : (∫ u in Ioi (0:ℝ), (conj airyUpperRaySlope)*
        airyEntire x ((conj airyUpperRaySlope)*(u:ℂ))) = conj Z := by
    let f (u : ℝ) := airyUpperRaySlope * airyEntire x (airyUpperRaySlope * (u : ℂ))
    have hConj (u : ℝ) :
        (conj airyUpperRaySlope) * airyEntire x ((conj airyUpperRaySlope) * (u : ℂ)) = conj (f u) := by
      change _ = conj (airyUpperRaySlope * airyEntire x (airyUpperRaySlope * (u : ℂ)))
      rw [map_mul, ← airyEntire_conj, map_mul, conj_ofReal]
    calc
      _ = ∫ u in Ioi (0 : ℝ), conj (f u) := integral_congr_ae (Eventually.of_forall hConj)
      _ = conj Z := integral_conj
  have hIm : Z.im = Real.pi * ai x := integral_airyUpperRay_im x
  have hZ : Z - conj Z = (2 * Real.pi * I : ℂ) * (ai x : ℂ) := by
    apply Complex.ext
    · simp [Complex.sub_re, Complex.mul_re, Complex.mul_im]
    · norm_num [Complex.sub_im, Complex.mul_im, Complex.mul_re, hIm]
      ring
  change Z - _ = _
  rw [hC]
  exact hZ

end

end AggarwalHuang
