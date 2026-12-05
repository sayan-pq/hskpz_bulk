module

public import HalfSpaceKPZ.Polymer.OConnellYorBadTimeExpectation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space

/-! # A geometric weighted bound for a restricted overlap moment -/

noncomputable section

public section

open MeasureTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem pow_div_factorial_le_inv_pow_mul_exp {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (n : ℕ) :
    x^n/(n.factorial:ℝ) ≤ a⁻¹^n*exp (a*x) := by
  have h := pow_div_factorial_le_exp (a*x) (mul_nonneg ha.le hx) n
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.mpr ha.le) n)
  refine (le_of_eq ?_).trans h'
  rw [mul_pow,inv_pow,← mul_div_assoc,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

/-- The order-`n+1` mass with a designated upper-strip cut is bounded by a
geometrically decaying factor, the square root of the mean strip mass, and a
single larger exponential moment of the full overlap. The exponential
moment parameter `a` can be chosen for the desired geometric rate. -/
theorem integral_oyGeometricStripMoment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X Y F : Ω → ℝ} {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hX : Measurable X) (hY : Measurable Y) (hYi : Integrable Y μ)
    (hFi : Integrable F μ) (hEi : Integrable (fun ω ↦ exp ((2*a+1)*X ω)) μ)
    (hPoint : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ X ω ∧ F ω ≤ Y ω*X ω^n/(n.factorial:ℝ)) :
    (∫ ω,F ω ∂μ) ≤ a⁻¹^n*√(∫ ω,Y ω ∂μ)*√(∫ ω,exp ((2*a+1)*X ω) ∂μ) := by
  let U (ω : Ω) := √(Y ω)
  let V (ω : Ω) := √(Y ω*exp (2*a*X ω))
  have mU : Measurable U := hY.sqrt
  have mV : Measurable V := (hY.mul ((hX.const_mul _).exp)).sqrt
  have hU₀ (ω : Ω) : 0 ≤ U ω := sqrt_nonneg _
  have hV₀ (ω : Ω) : 0 ≤ V ω := sqrt_nonneg _
  have hU2 : (fun ω ↦ (U ω)^2) =ᵐ[μ] Y := hPoint.mono fun ω hω ↦ sq_sqrt hω.1
  have hV2 : (fun ω ↦ (V ω)^2) =ᵐ[μ] fun ω ↦ Y ω*exp (2*a*X ω) :=
    hPoint.mono fun ω hω ↦ sq_sqrt (mul_nonneg hω.1 (exp_pos _).le)
  have hDom : ∀ᵐ ω ∂μ, V ω^2 ≤ exp ((2*a+1)*X ω) := by
    filter_upwards [hPoint,hV2] with ω ⟨hY₀,hYX,_⟩ hEq
    rw [hEq]
    have hXE : X ω ≤ exp (X ω) := (le_add_of_nonneg_right zero_le_one : X ω ≤ X ω+1).trans (add_one_le_exp _)
    calc
      _ ≤ exp (X ω)*exp (2*a*X ω) := mul_le_mul_of_nonneg_right (hYX.trans hXE) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hUi : Integrable (fun ω ↦ (U ω)^2) μ := hYi.congr hU2.symm
  have hVi : Integrable (fun ω ↦ (V ω)^2) μ :=
    hEi.mono_nonneg (mV.pow_const _).aestronglyMeasurable (ae_of_all _ fun _ ↦ sq_nonneg _) hDom
  have hH : (2:ℝ).HolderConjugate 2 := holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hUL := (memLp_two_iff_integrable_sq mU.aestronglyMeasurable).mpr hUi
  have hVL := (memLp_two_iff_integrable_sq mV.aestronglyMeasurable).mpr hVi
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hH (ae_of_all _ hU₀) (ae_of_all _ hV₀)
    (by simpa using hUL) (by simpa using hVL)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hCS
  rw [integral_congr_ae hU2] at hCS
  have hUV : (fun ω ↦ U ω*V ω) =ᵐ[μ] fun ω ↦ Y ω*exp (a*X ω) := by
    filter_upwards [hPoint] with ω hω
    have hRoot : √(exp (2*a*X ω)) = exp (a*X ω) := by
      rw [Real.sqrt_eq_rpow,← Real.exp_mul]
      congr 1
      ring
    dsimp only [U,V]
    rw [sqrt_mul hω.1,hRoot,← mul_assoc,mul_self_sqrt hω.1]
  have hUVi : Integrable (fun ω ↦ U ω*V ω) μ := by
    refine ((hUi.add hVi).div_const 2).mono' (mU.mul mV).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hU₀ ω) (hV₀ ω))]
      change U ω*V ω ≤ (U ω^2+V ω^2)/2
      nlinarith [sq_nonneg (U ω-V ω)]
  calc
    _ ≤ ∫ ω, a⁻¹^n*(U ω*V ω) ∂μ := by
      apply integral_mono_ae hFi (hUVi.const_mul _)
      filter_upwards [hPoint,hUV] with ω ⟨hY₀,hYX,hF⟩ hEq
      rw [hEq]
      refine hF.trans ?_
      rw [mul_div_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pow_div_factorial_le_inv_pow_mul_exp (hY₀.trans hYX) ha n) hY₀
    _ ≤ a⁻¹^n*(√(∫ ω,Y ω ∂μ)*√(∫ ω,V ω^2 ∂μ)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (integral_mono_ae hVi hEi hDom)) (by positivity)

end HalfSpaceKPZ.Polymer
