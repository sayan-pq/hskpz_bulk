import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-!
# Stability of the inverse characteristic map in Lemma 24.8

At a point in the upper half plane satisfying the imaginary part of
the characteristic equation, the real part of the derivative of the
characteristic map is a positive weighted integral.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

def stieltjesQuadraticDenominator (w : ℂ) (x : ℝ) : ℝ :=
  (x-w.re)^2+w.im^2

def stieltjesInverseSquareIntegral (μ : Measure ℝ) (w : ℂ) : ℂ :=
  ∫ x, (((x:ℂ)-w)⁻¹)^2 ∂μ

private theorem stieltjesQuadraticDenominator_pos {w : ℂ} (hw : 0 < w.im) (x : ℝ) :
    0 < stieltjesQuadraticDenominator w x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hw 2)

theorem normSq_sub_real_eq_stieltjesQuadraticDenominator (w : ℂ) (x : ℝ) :
    Complex.normSq ((x:ℂ)-w) = stieltjesQuadraticDenominator w x := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_sub,stieltjesQuadraticDenominator]
  ring

private theorem integrable_inv_sq_stieltjesDenominator
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im) (n : ℕ) :
    Integrable (fun x => (stieltjesQuadraticDenominator w x)⁻¹^n) μ := by
  have hF : Continuous (stieltjesQuadraticDenominator w) := by
    unfold stieltjesQuadraticDenominator
    fun_prop
  have hM := (hF.measurable.inv.pow_const n).aestronglyMeasurable (μ := μ)
  refine (integrable_const ((w.im^2)⁻¹^n)).mono' hM (ae_of_all _ fun x => ?_)
  have hD : w.im^2 ≤ stieltjesQuadraticDenominator w x :=
    le_add_of_nonneg_left (sq_nonneg _)
  rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (stieltjesQuadraticDenominator_pos hw x).le) _)]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (stieltjesQuadraticDenominator_pos hw x).le)
    ((inv_le_inv₀ (stieltjesQuadraticDenominator_pos hw x) (pow_pos hw 2)).mpr hD) _

private theorem integrable_stieltjesInverseSquare
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun x : ℝ => (((x:ℂ)-w)⁻¹)^2) μ := by
  have hF : Continuous (fun x : ℝ => (x:ℂ)-w) := Complex.continuous_ofReal.sub continuous_const
  refine (integrable_const (w.im⁻¹^2)).mono' (hF.measurable.inv.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hW : w.im ≤ ‖(x:ℂ)-w‖ := by
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw] using
      Complex.abs_im_le_norm ((x:ℂ)-w)
  rw [norm_pow,norm_inv]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
    ((inv_le_inv₀ (hw.trans_le hW) hw).mpr hW) _

theorem re_stieltjesInverseSquareIntegrand {w : ℂ} (hw : 0 < w.im) (x : ℝ) :
    (((((x:ℂ)-w)⁻¹)^2).re) = (stieltjesQuadraticDenominator w x)⁻¹ -
      2*w.im^2*((stieltjesQuadraticDenominator w x)⁻¹)^2 := by
  rw [pow_two,Complex.mul_re,Complex.inv_re,Complex.inv_im,
    normSq_sub_real_eq_stieltjesQuadraticDenominator]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub]
  have hp := stieltjesQuadraticDenominator_pos hw x
  field_simp [hp.ne']
  unfold stieltjesQuadraticDenominator
  ring

theorem re_one_sub_stieltjesInverseSquareIntegral
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im)
    {τ : ℝ} (hτ : 0 < τ)
    (hEq : (∫ x, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) = τ⁻¹) :
    (1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w).re =
      2*τ*w.im^2*(∫ x, ((stieltjesQuadraticDenominator w x)⁻¹)^2 ∂μ) := by
  have h₁ := integrable_inv_sq_stieltjesDenominator μ hw 1
  have h₂ := integrable_inv_sq_stieltjesDenominator μ hw 2
  simp only [pow_one] at h₁
  unfold stieltjesInverseSquareIntegral
  rw [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  have hRe := integral_re (integrable_stieltjesInverseSquare μ hw)
  change (∫ x, ((((x:ℂ)-w)⁻¹)^2).re ∂μ) = (∫ x, (((x:ℂ)-w)⁻¹)^2 ∂μ).re at hRe
  rw [← hRe]
  simp_rw [re_stieltjesInverseSquareIntegrand hw]
  rw [integral_sub h₁ (h₂.const_mul _),integral_const_mul,hEq]
  have hh : τ*τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  nlinarith only [hh]

theorem norm_one_sub_stieltjesInverseSquareIntegral_ge
    (μ : Measure ℝ) [IsFiniteMeasure μ] {w : ℂ} (hw : 0 < w.im)
    {τ : ℝ} (hτ : 0 < τ)
    (hEq : (∫ x, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) = τ⁻¹)
    {D θ : ℝ}
    (hLocal : θ/τ ≤ ∫ x in Icc (w.re-D) (w.re+D), (stieltjesQuadraticDenominator w x)⁻¹ ∂μ) :
    2*θ*w.im^2/(D^2+w.im^2) ≤ ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w‖ := by
  let I := Icc (w.re-D) (w.re+D)
  let v := D^2+w.im^2
  have hv : 0 < v := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hw 2)
  have h₁ := integrable_inv_sq_stieltjesDenominator μ hw 1
  have h₂ := integrable_inv_sq_stieltjesDenominator μ hw 2
  simp only [pow_one] at h₁
  have hNear (x : ℝ) (hx : x ∈ I) :
      (stieltjesQuadraticDenominator w x)⁻¹*v⁻¹ ≤ ((stieltjesQuadraticDenominator w x)⁻¹)^2 := by
    have hp := stieltjesQuadraticDenominator_pos hw x
    have hA : |x-w.re| ≤ D := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hB : stieltjesQuadraticDenominator w x ≤ v := by
      exact add_le_add_left (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA 2) _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hv hp).mpr hB) (inv_nonneg.mpr hp.le)
  have hInt :
      (∫ x in I, (stieltjesQuadraticDenominator w x)⁻¹ ∂μ)*v⁻¹ ≤
        ∫ x, ((stieltjesQuadraticDenominator w x)⁻¹)^2 ∂μ := by
    rw [← integral_mul_const]
    refine (setIntegral_mono_on (h₁.mul_const _).integrableOn h₂.integrableOn
      measurableSet_Icc hNear).trans ?_
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) h₂
  have hμ := (mul_le_mul_of_nonneg_right hLocal (inv_nonneg.mpr hv.le)).trans hInt
  have h := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 2*τ*w.im^2 by positivity)
  have he : 2*τ*w.im^2*(θ/τ*v⁻¹) = 2*θ*w.im^2/v := by
    field_simp [hτ.ne',hv.ne']
  rw [he,← re_one_sub_stieltjesInverseSquareIntegral μ hw hτ hEq] at h
  exact h.trans (Complex.re_le_norm _)

end

end AggarwalHuang
