module

public import HalfSpaceKPZ.Polymer.AiryKernelFredholm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The Airy differential equation in the contour normalization -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private abbrev airyRealPhase (x v : ℝ) : ℝ := (1-x)*v-v^3/3
private abbrev airyGaussian (v : ℝ) : ℝ := Real.exp (-v^2)
private abbrev airyPrefactor (x : ℝ) : ℝ := Real.exp (1/3-x)/(2*Real.pi)

private def airyIntegrandFirst (x v : ℝ) : ℝ :=
  airyGaussian v*(v*Real.sin (airyRealPhase x v))

private def airyIntegrandSecond (x v : ℝ) : ℝ :=
  airyGaussian v*(-v^2*Real.cos (airyRealPhase x v))

private theorem integrable_airyGaussian_abs_pow (j : ℕ) :
    Integrable (fun v : ℝ ↦ |v|^j*airyGaussian v) := by
  have h : Integrable (fun v : ℝ ↦ v^j*airyGaussian v) := by
    simpa only [airyGaussian,rpow_natCast,neg_mul,one_mul] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (j:ℕ))
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
  simpa only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)] using h.norm

private theorem norm_airyIntegrandFirst_le (x v : ℝ) :
    ‖airyIntegrandFirst x v‖ ≤ |v|^1*airyGaussian v := by
  simp only [airyIntegrandFirst,norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_eq_abs,pow_one]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

private theorem norm_airyIntegrandSecond_le (x v : ℝ) :
    ‖airyIntegrandSecond x v‖ ≤ |v|^2*airyGaussian v := by
  simp only [airyIntegrandSecond,norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),norm_neg,norm_pow,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg |v|) (Real.abs_cos_le_one _))
    (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

private theorem integrable_airyIntegrandFirst (x : ℝ) : Integrable (airyIntegrandFirst x) :=
  (integrable_airyGaussian_abs_pow 1).mono'
    (show Continuous (airyIntegrandFirst x) by unfold airyIntegrandFirst; fun_prop).aestronglyMeasurable
    (ae_of_all _ (norm_airyIntegrandFirst_le x))

private theorem integrable_airyIntegrandSecond (x : ℝ) : Integrable (airyIntegrandSecond x) :=
  (integrable_airyGaussian_abs_pow 2).mono'
    (show Continuous (airyIntegrandSecond x) by unfold airyIntegrandSecond; fun_prop).aestronglyMeasurable
    (ae_of_all _ (norm_airyIntegrandSecond_le x))

private theorem hasDerivAt_airyRealPhase_x (x v : ℝ) :
    HasDerivAt (fun w ↦ airyRealPhase w v) (-v) x := by
  have h := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).mul_const v).sub_const (v^3/3)
  simpa only [airyRealPhase,Pi.sub_apply,id_eq,zero_sub,neg_one_mul] using h

private theorem hasDerivAt_airyIntegrand_x (x v : ℝ) :
    HasDerivAt (fun w ↦ airyIntegrand w v) (airyIntegrandFirst x v) x := by
  have h := (hasDerivAt_airyRealPhase_x x v).cos.const_mul (airyGaussian v)
  change HasDerivAt (fun y ↦ airyGaussian v*Real.cos (airyRealPhase y v))
    (airyIntegrandFirst x v) x
  convert h using 1
  unfold airyIntegrandFirst
  ring

private theorem hasDerivAt_airyIntegrandFirst_x (x v : ℝ) :
    HasDerivAt (fun w ↦ airyIntegrandFirst w v) (airyIntegrandSecond x v) x := by
  have h := ((hasDerivAt_airyRealPhase_x x v).sin.const_mul v).const_mul (airyGaussian v)
  change HasDerivAt (fun y ↦ airyGaussian v*(v*Real.sin (airyRealPhase y v)))
    (airyIntegrandSecond x v) x
  convert h using 1
  unfold airyIntegrandSecond
  ring

private theorem hasDerivAt_integral_airyIntegrand (x : ℝ) :
    HasDerivAt (fun w ↦ ∫ v : ℝ, airyIntegrand w v) (∫ v : ℝ, airyIntegrandFirst x v) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall fun y ↦ (integrable_airyIntegrand y).aestronglyMeasurable)
    (integrable_airyIntegrand x) (integrable_airyIntegrandFirst x).aestronglyMeasurable
    (ae_of_all _ fun v y _ ↦ norm_airyIntegrandFirst_le y v) (integrable_airyGaussian_abs_pow 1)
    (ae_of_all _ fun v y _ ↦ hasDerivAt_airyIntegrand_x y v)).2

private theorem hasDerivAt_integral_airyIntegrandFirst (x : ℝ) :
    HasDerivAt (fun w ↦ ∫ v : ℝ, airyIntegrandFirst w v) (∫ v : ℝ, airyIntegrandSecond x v) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall fun y ↦ (integrable_airyIntegrandFirst y).aestronglyMeasurable)
    (integrable_airyIntegrandFirst x) (integrable_airyIntegrandSecond x).aestronglyMeasurable
    (ae_of_all _ fun v y _ ↦ norm_airyIntegrandSecond_le y v) (integrable_airyGaussian_abs_pow 2)
    (ae_of_all _ fun v y _ ↦ hasDerivAt_airyIntegrandFirst_x y v)).2

private theorem hasDerivAt_airyPrefactor (x : ℝ) :
    HasDerivAt airyPrefactor (-airyPrefactor x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 1/3-y) (-1) x := by
    have h := (hasDerivAt_const x (1/3:ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun y : ℝ ↦ 1/3-y) (0-1) x at h
    rwa [zero_sub] at h
  simpa only [airyPrefactor,mul_neg,mul_one,neg_div] using hd.exp.div_const (2*Real.pi)

private def airyFirstDerivative (x : ℝ) : ℝ :=
  airyPrefactor x*((∫ v : ℝ, airyIntegrandFirst x v)-(∫ v : ℝ, airyIntegrand x v))

private theorem hasDerivAt_airyAi_first (x : ℝ) : HasDerivAt airyAi (airyFirstDerivative x) x := by
  unfold airyAi airyFirstDerivative
  convert (hasDerivAt_airyPrefactor x).mul (hasDerivAt_integral_airyIntegrand x) using 1
  ring

private theorem airyIntegrals_relation (x : ℝ) :
    (∫ v : ℝ, airyIntegrandSecond x v)-2*(∫ v : ℝ, airyIntegrandFirst x v)+
      (1-x)*(∫ v : ℝ, airyIntegrand x v) = 0 := by
  let G (v : ℝ) := airyGaussian v*Real.sin (airyRealPhase x v)
  let F (v : ℝ) := airyIntegrandSecond x v-2*airyIntegrandFirst x v+(1-x)*airyIntegrand x v
  have hF : Integrable F :=
    ((integrable_airyIntegrandSecond x).sub ((integrable_airyIntegrandFirst x).const_mul 2)).add
      ((integrable_airyIntegrand x).const_mul (1-x))
  have hG : Integrable G := by
    have hBase : Integrable airyGaussian := by
      simpa only [pow_zero,one_mul] using integrable_airyGaussian_abs_pow 0
    apply hBase.mono' (show Continuous G by unfold G; fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun v ↦ by
      unfold G
      rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)
  have hd (v : ℝ) : HasDerivAt G (F v) v := by
    have h₁ : HasDerivAt airyGaussian (-(2*v)*airyGaussian v) v := by
      have h := (((hasDerivAt_id v).pow 2).neg).exp
      convert h using 1 <;> simp [airyGaussian,Pi.neg_apply,Pi.pow_apply, mul_comm]
    have h₂ : HasDerivAt (airyRealPhase x) (1-x-v^2) v := by
      have ha := (hasDerivAt_id v).const_mul (1-x)
      have hb := ((hasDerivAt_id v).pow 3).div_const 3
      convert ha.sub hb using 1
      · funext t
        rfl
      · norm_num
    convert h₁.mul h₂.sin using 1
    unfold F airyIntegrand airyIntegrandFirst airyIntegrandSecond
    ring
  have hi := integral_eq_zero_of_hasDerivAt_of_integrable hd hF hG
  have h₁ := integral_sub (integrable_airyIntegrandSecond x) ((integrable_airyIntegrandFirst x).const_mul 2)
  have h₂ := integral_add ((integrable_airyIntegrandSecond x).sub ((integrable_airyIntegrandFirst x).const_mul 2))
    ((integrable_airyIntegrand x).const_mul (1-x))
  change (∫ v : ℝ, airyIntegrandSecond x v-2*airyIntegrandFirst x v) =
    (∫ v : ℝ, airyIntegrandSecond x v)-(∫ v : ℝ, 2*airyIntegrandFirst x v) at h₁
  change (∫ v : ℝ, F v) =
    (∫ v : ℝ, airyIntegrandSecond x v-2*airyIntegrandFirst x v)+(∫ v : ℝ, (1-x)*airyIntegrand x v) at h₂
  rw [h₁,integral_const_mul,integral_const_mul] at h₂
  exact h₂.symm.trans hi

/-- The actual contour-normalized Airy function is differentiable. -/
theorem hasDerivAt_airyAi (x : ℝ) : HasDerivAt airyAi (deriv airyAi x) x :=
  (hasDerivAt_airyAi_first x).differentiableAt.hasDerivAt

/-- The real Airy function used in the kernel solves `Ai''(x)=x Ai(x)`. -/
theorem hasDerivAt_deriv_airyAi (x : ℝ) : HasDerivAt (deriv airyAi) (x*airyAi x) x := by
  have hd : deriv airyAi = airyFirstDerivative :=
    funext fun y ↦ (hasDerivAt_airyAi_first y).deriv
  rw [hd]
  have h := (hasDerivAt_airyPrefactor x).mul
    ((hasDerivAt_integral_airyIntegrandFirst x).sub (hasDerivAt_integral_airyIntegrand x))
  change HasDerivAt airyFirstDerivative
    (-airyPrefactor x*((∫ v : ℝ, airyIntegrandFirst x v)-(∫ v : ℝ, airyIntegrand x v))+
        airyPrefactor x*((∫ v : ℝ, airyIntegrandSecond x v)-(∫ v : ℝ, airyIntegrandFirst x v))) x at h
  convert h using 1
  unfold airyAi
  linear_combination -(airyPrefactor x) * airyIntegrals_relation x

/-- The first derivative has the same exponential positive tail
as the fixed vertical-contour representation of the Airy function. -/
theorem exists_norm_deriv_airyAi_le_exp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖deriv airyAi x‖ ≤ C*Real.exp (-x) := by
  let G (v : ℝ) := airyGaussian v
  let H (v : ℝ) := |v|^1*airyGaussian v
  have iG : Integrable G := by simpa only [G,pow_zero,one_mul] using integrable_airyGaussian_abs_pow 0
  have iH : Integrable H := integrable_airyGaussian_abs_pow 1
  let C := (Real.exp (1/3)/(2*Real.pi))*((∫ v : ℝ, H v)+(∫ v : ℝ, G v))
  have fg : 0 ≤ (∫ v : ℝ, G v) := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have fh : 0 ≤ (∫ v : ℝ, H v) := integral_nonneg fun _ ↦ by unfold H; positivity
  refine ⟨C,by unfold C; positivity,fun x ↦ ?_⟩
  have h₁ : ‖∫ v : ℝ, airyIntegrand x v‖ ≤ ∫ v : ℝ, G v := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono (integrable_airyIntegrand x).norm iG ?_)
    intro v
    change ‖airyIntegrand x v‖ ≤ G v
    unfold airyIntegrand
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have h₂ : ‖∫ v : ℝ, airyIntegrandFirst x v‖ ≤ ∫ v : ℝ, H v :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono (integrable_airyIntegrandFirst x).norm iH (norm_airyIntegrandFirst_le x))
  rw [(hasDerivAt_airyAi_first x).deriv,airyFirstDerivative,norm_mul,
    Real.norm_of_nonneg (by unfold airyPrefactor; positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₂ h₁))
    (by unfold airyPrefactor; positivity)).trans_eq ?_
  unfold C airyPrefactor
  rw [sub_eq_add_neg,Real.exp_add]
  ring


private def airyEnergy (x : ℝ) : ℝ := (deriv airyAi x)^2-x*(airyAi x)^2

private theorem hasDerivAt_airyEnergy (x : ℝ) : HasDerivAt airyEnergy (-(airyAi x)^2) x := by
  have h₁ := (hasDerivAt_deriv_airyAi x).pow 2
  have h₂ := (hasDerivAt_id x).mul ((hasDerivAt_airyAi_first x).pow 2)
  rw [← (hasDerivAt_airyAi_first x).deriv] at h₂
  convert h₁.sub h₂ using 1
  · rfl
  · simp only [Nat.cast_ofNat,id_eq,Pi.pow_apply,one_mul]
    ring

private theorem tendsto_airyEnergy_zero : Tendsto airyEnergy atTop (𝓝 0) := by
  obtain ⟨C,hC,hD⟩ := exists_norm_deriv_airyAi_le_exp
  have hE : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hD₀ : Tendsto (deriv airyAi) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hD (by simpa only [mul_zero] using hE.const_mul C)
  have hA₀ : Tendsto (fun x : ℝ ↦ x*(airyAi x)^2) atTop (𝓝 0) := by
    have hBound₀ : Tendsto (fun x : ℝ ↦ x*Real.exp (-(2:ℝ)*x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,neg_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 2 (by norm_num))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hBound₀.const_mul (airyBoundConstant^2))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_airyAi_le x) 2
    rw [norm_mul,Real.norm_of_nonneg hx,norm_pow]
    calc
      _ ≤ x*(airyBoundConstant*Real.exp (-x))^2 := mul_le_mul_of_nonneg_left h hx
      _ = _ := by rw [mul_pow,← Real.exp_natCast_mul]; push_cast; ring_nf
  unfold airyEnergy
  simpa only [zero_pow (Nat.succ_ne_zero 1),sub_zero] using (hD₀.pow 2).sub hA₀

private theorem integrableOn_airyAi_sq_shifted (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (airyAi (x+u))^2) (Ioi 0) := by
  let C := airyBoundConstant^2*Real.exp (-2*x)
  let B (u : ℝ) := C*Real.exp (-2*u)
  have iB : IntegrableOn B (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul C
  refine iB.mono' (show Continuous (fun u : ℝ ↦ (airyAi (x+u))^2) from
    (continuous_airyAi.comp (continuous_const.add continuous_id)).pow 2).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_airyAi_le (x+u)) 2).trans_eq ?_
  unfold B C
  rw [mul_pow,← Real.exp_natCast_mul,mul_assoc,← Real.exp_add]
  push_cast
  ring_nf

/-- The diagonal of the Airy kernel is the first-derivative square minus
the position times the Airy-function square. -/
theorem airyKernel_diag_eq_deriv (x : ℝ) :
    airyKernel x x = (deriv airyAi x)^2-x*(airyAi x)^2 := by
  let G (u : ℝ) := airyEnergy (x+u)
  let F (u : ℝ) := -(airyAi (x+u))^2
  have hD (u : ℝ) : HasDerivAt G (F u) u := by
    have h := (hasDerivAt_airyEnergy (x+u)).comp u ((hasDerivAt_id u).const_add x)
    simpa only [G,F,Function.comp_def,mul_one] using h
  have hLim : Tendsto G atTop (𝓝 0) := tendsto_airyEnergy_zero.comp
    (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hi : (∫ u in Ioi (0:ℝ), F u) = 0-G 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hD u) (integrableOn_airyAi_sq_shifted x).neg hLim
  unfold F at hi
  rw [integral_neg] at hi
  unfold G airyEnergy at hi
  rw [add_zero] at hi
  unfold airyKernel
  simp_rw [← pow_two]
  linarith

/-- The Airy kernel satisfies the Christoffel–Darboux identity. -/
theorem sub_mul_airyKernel_eq (x y : ℝ) :
    (x - y) * airyKernel x y =
      airyAi x * deriv airyAi y - deriv airyAi x * airyAi y := by
  let W (u : ℝ) := airyAi (x + u) * deriv airyAi (y + u) -
    deriv airyAi (x + u) * airyAi (y + u)
  have hW (u : ℝ) :
      HasDerivAt W ((y - x) * (airyAi (x + u) * airyAi (y + u))) u := by
    have hA (z : ℝ) : HasDerivAt (fun v ↦ airyAi (z + v)) (deriv airyAi (z + u)) u := by
      rw [(hasDerivAt_airyAi_first (z + u)).deriv]
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_airyAi_first (z + u)).comp u ((hasDerivAt_id u).const_add z)
    have hD (z : ℝ) :
        HasDerivAt (fun v ↦ deriv airyAi (z + v)) ((z + u) * airyAi (z + u)) u := by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_deriv_airyAi (z + u)).comp u ((hasDerivAt_id u).const_add z)
    convert ((hA x).mul (hD y)).sub ((hD x).mul (hA y)) using 1
    ring
  have hExp : Tendsto (fun z : ℝ ↦ Real.exp (-z)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hA₀ : Tendsto airyAi atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) norm_airyAi_le
      (by simpa only [mul_zero] using hExp.const_mul airyBoundConstant)
  obtain ⟨C, _, hC⟩ := exists_norm_deriv_airyAi_le_exp
  have hD₀ : Tendsto (deriv airyAi) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hC
      (by simpa only [mul_zero] using hExp.const_mul C)
  have shift (z : ℝ) : Tendsto (fun u : ℝ ↦ z + u) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hLim : Tendsto W atTop (𝓝 0) := by
    simpa only [W, Function.comp_def, mul_zero, sub_zero] using
      ((hA₀.comp (shift x)).mul (hD₀.comp (shift y))).sub
        ((hD₀.comp (shift x)).mul (hA₀.comp (shift y)))
  have hInt : IntegrableOn (fun u ↦ airyAi (x + u) * airyAi (y + u)) (Ioi 0) := by
    refine ((Lp.memLp (airyFeature x)).integrable_mul (Lp.memLp (airyFeature y))).congr ?_
    filter_upwards [coeFn_airyFeature x, coeFn_airyFeature y] with u hx hy
    simp only [Pi.mul_apply, hx, hy]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun u _ ↦ hW u) (hInt.const_mul (y - x)) hLim
  rw [integral_const_mul, ← airyKernel] at h
  dsimp only [W] at h
  simp only [add_zero] at h
  linear_combination -h

end HalfSpaceKPZ.Polymer
