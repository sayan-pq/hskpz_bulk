module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterApproximation
import Mathlib.MeasureTheory.Function.L2Space

/-! # Square-integrability of integral operators with bounded kernel masses -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A nonnegative kernel with uniformly bounded masses in both variables
maps square-integrable functions to square-integrable functions. -/
theorem memLp_integral_of_nonneg_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (K : X × Y → ℝ) (mK : Measurable K) (hK : ∀ z, 0 ≤ K z)
    (f : Y → ℂ) (mf : Measurable f) (hf : MemLp f 2 ν) {C : ℝ}
    (hKrow : ∀ x, Integrable (fun y ↦ K (x,y)) ν ∧ ∫ y, K (x,y) ∂ν ≤ C)
    (hKcol : ∀ y, Integrable (fun x ↦ K (x,y)) μ ∧ ∫ x, K (x,y) ∂μ ≤ C) :
    (∀ᵐ x ∂μ, Integrable (fun y ↦ (K (x,y):ℂ)*f y) ν) ∧
      MemLp (fun x ↦ ∫ y, (K (x,y):ℂ)*f y ∂ν) 2 μ := by
  let F (x : X) := ∫ y, (K (x,y):ℂ)*f y ∂ν
  let G (z : X × Y) := K z * ‖f z.2‖^2
  have mG : Measurable G := mK.mul ((mf.comp measurable_snd).norm.pow_const _)
  have hG (z : X × Y) : 0 ≤ G z := mul_nonneg (hK z) (sq_nonneg _)
  have hSq : Integrable (fun y ↦ ‖f y‖^2) ν := hf.norm.integrable_sq
  have hI : Integrable G (μ.prod ν) := by
    refine ⟨mG.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [norm_of_nonneg (hG _)]
    rw [lintegral_prod_symm _ mG.ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal C * ENNReal.ofReal (‖f y‖^2) ∂ν := by
        refine lintegral_mono (fun y ↦ ?_)
        unfold G
        simp_rw [ENNReal.ofReal_mul (hK _)]
        have mk : Measurable (fun x : X ↦ ENNReal.ofReal (K (x,y))) :=
          (mK.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        rw [lintegral_mul_const'' _ mk.aemeasurable,
          ← ofReal_integral_eq_lintegral_ofReal (hKcol y).1 (ae_of_all _ fun x ↦ hK (x,y))]
        gcongr
        exact (hKcol y).2
      _ < ⊤ := by
        rw [lintegral_const_mul'' _ (mf.norm.pow_const 2).ennreal_ofReal.aemeasurable,
          ← ofReal_integral_eq_lintegral_ofReal hSq (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have mF : Measurable F :=
    ((Complex.continuous_ofReal.measurable.comp mK).mul (mf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hFiber : ∀ᵐ x ∂μ, Integrable (fun y ↦ (K (x,y):ℂ)*f y) ν ∧
      ‖F x‖^2 ≤ C * (∫ y, G (x,y) ∂ν) := by
    filter_upwards [hI.prod_right_ae] with x hx
    let U (y : Y) := sqrt (K (x,y))
    let V (y : Y) := U y * ‖f y‖
    have mU : Measurable U := Real.continuous_sqrt.measurable.comp
      (mK.comp (measurable_const.prodMk measurable_id))
    have mV : Measurable V := mU.mul mf.norm
    have hU (y : Y) : 0 ≤ U y := sqrt_nonneg _
    have hV (y : Y) : 0 ≤ V y := mul_nonneg (hU y) (norm_nonneg _)
    have hUU (y : Y) : U y ^ 2 = K (x,y) := sq_sqrt (hK (x,y))
    have hVV (y : Y) : V y ^ 2 = G (x,y) := by rw [show V y = U y * ‖f y‖ from rfl,mul_pow,hUU]
    have hUV (y : Y) : U y*V y = K (x,y)*‖f y‖ := by
      unfold V
      rw [← mul_assoc,← pow_two,hUU]
    have hUI : Integrable (fun y ↦ U y ^ 2) ν := by simp_rw [hUU]; exact (hKrow x).1
    have hVI : Integrable (fun y ↦ V y ^ 2) ν := by simp_rw [hVV]; exact hx
    have hInt : Integrable (fun y ↦ (K (x,y):ℂ)*f y) ν := by
      refine ((hUI.add hVI).div_const 2).mono'
        (((Complex.continuous_ofReal.measurable.comp (mK.comp (measurable_const.prodMk measurable_id))).mul
          mf).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hK (x,y)),Pi.add_apply]
      rw [← hUV]
      nlinarith [sq_nonneg (U y-V y)]
    refine ⟨hInt,?_⟩
    have hTwo : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
    have hUL := (memLp_two_iff_integrable_sq mU.aestronglyMeasurable).mpr hUI
    have hVL := (memLp_two_iff_integrable_sq mV.aestronglyMeasurable).mpr hVI
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hTwo (ae_of_all _ hU) (ae_of_all _ hV)
      (by simpa using hUL) (by simpa using hVL)
    simp only [Real.rpow_two,← Real.sqrt_eq_rpow,hUV,hUU,hVV] at hH
    have hF : ‖F x‖ ≤ sqrt (∫ y, K (x,y) ∂ν) * sqrt (∫ y, G (x,y) ∂ν) := by
      unfold F
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hK (x,_))]
      exact hH
    have hK₀ : 0 ≤ ∫ y, K (x,y) ∂ν := integral_nonneg fun y ↦ hK (x,y)
    have hG₀ : 0 ≤ ∫ y, G (x,y) ∂ν := integral_nonneg fun y ↦ hG (x,y)
    calc
      ‖F x‖^2 ≤ (sqrt (∫ y, K (x,y) ∂ν) * sqrt (∫ y, G (x,y) ∂ν))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hF 2
      _ = (∫ y, K (x,y) ∂ν) * (∫ y, G (x,y) ∂ν) := by rw [mul_pow,sq_sqrt hK₀,sq_sqrt hG₀]
      _ ≤ C*(∫ y, G (x,y) ∂ν) := mul_le_mul_of_nonneg_right (hKrow x).2 hG₀
  refine ⟨hFiber.mono fun _ h ↦ h.1,(memLp_two_iff_integrable_sq_norm mF.aestronglyMeasurable).mpr ?_⟩
  refine (hI.integral_prod_left.const_mul C).mono' (mF.norm.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hFiber] with x hx
  simpa only [norm_of_nonneg (sq_nonneg _)] using hx.2

end HalfSpaceKPZ.Polymer
