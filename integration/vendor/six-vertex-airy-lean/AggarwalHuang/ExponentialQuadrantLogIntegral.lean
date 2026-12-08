import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A universal exponentially weighted quadrant logarithm bound

The logarithmic singularity is dominated by a half-power Gamma
integrand.  Factorization of the actual product integrals gives a
universal finite bound without any geometric contour hypothesis.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

def positiveExponentialMeasure : Measure ℝ := volume.restrict (Ioi 0)

instance : SFinite positiveExponentialMeasure :=
  inferInstanceAs (SFinite ((volume : Measure ℝ).restrict (Ioi 0)))

theorem integrable_positive_exp_neg :
    Integrable (fun q : ℝ => Real.exp (-q)) positiveExponentialMeasure :=
  integrableOn_exp_neg_Ioi 0

theorem integral_positive_exp_neg :
    (∫ q : ℝ,Real.exp (-q) ∂positiveExponentialMeasure)=1 :=
  integral_exp_neg_Ioi_zero

theorem integrable_positive_exp_first :
    Integrable (fun q : ℝ => Real.exp (-q)*q) positiveExponentialMeasure := by
  simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using!
    (Real.GammaIntegral_convergent (s := 2) (by norm_num))

theorem integral_positive_exp_first :
    (∫ q : ℝ,Real.exp (-q)*q ∂positiveExponentialMeasure)=1 := by
  have h := Real.Gamma_eq_integral (s := 2) (by norm_num)
  simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.Gamma_ofNat_eq_factorial,
    Nat.factorial_one,Nat.cast_one] using! h.symm

theorem integrable_positive_exp_half_inverse :
    Integrable (fun q : ℝ => Real.exp (-q)*q^(-(1/2:ℝ))) positiveExponentialMeasure := by
  simpa only [show (1/2:ℝ)-1= -(1/2:ℝ) by norm_num] using!
    (Real.GammaIntegral_convergent (s := 1/2) (by norm_num))

theorem integral_positive_exp_half_inverse :
    (∫ q : ℝ,Real.exp (-q)*q^(-(1/2:ℝ)) ∂positiveExponentialMeasure)=Real.sqrt Real.pi := by
  have h := Real.Gamma_eq_integral (s := 1/2) (by norm_num)
  simpa only [show (1/2:ℝ)-1= -(1/2:ℝ) by norm_num,Real.Gamma_one_half_eq] using! h.symm

/-- An integrable one-coordinate bound avoids a two-variable
reciprocal singularity. -/
theorem abs_log_add_le_half_inverse {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    |Real.log (q+r)| ≤ q+r+2*q^(-(1/2:ℝ)) := by
  have hu : 0 < q+r := add_pos hq hr
  have hInv : (q+r)⁻¹ ≤ q⁻¹ := (inv_le_inv₀ hu hq).mpr (le_add_of_nonneg_right hr.le)
  have hPow := Real.rpow_le_rpow (inv_nonneg.mpr hu.le) hInv (by norm_num : 0 ≤ (1/2:ℝ))
  have hLog := Real.log_le_rpow_div (inv_nonneg.mpr hu.le) (by norm_num : 0 < (1/2:ℝ))
  rw [Real.log_inv] at hLog
  have hNeg : -Real.log (q+r) ≤ 2*q^(-(1/2:ℝ)) := by
    calc
      _ ≤ 2*((q+r)⁻¹)^(1/2:ℝ) := by linarith only [hLog]
      _ ≤ 2*(q⁻¹)^(1/2:ℝ) := mul_le_mul_of_nonneg_left hPow (by norm_num)
      _ = _ := by rw [Real.rpow_neg_eq_inv_rpow]
  have hPow0 : 0 ≤ q^(-(1/2:ℝ)) := Real.rpow_nonneg hq.le _
  rw [abs_le]
  constructor
  · linarith only [hNeg,hu]
  · have h := Real.log_le_self hu.le
    linarith only [h,hPow0]

def exponentialQuadrantLogKernel (p : ℝ × ℝ) : ℝ :=
  Real.exp (-p.1-p.2)*|Real.log (p.1+p.2)|

def exponentialQuadrantLogMajorant (p : ℝ × ℝ) : ℝ :=
  (Real.exp (-p.1)*p.1)*Real.exp (-p.2)+
    Real.exp (-p.1)*(Real.exp (-p.2)*p.2)+
      2*((Real.exp (-p.1)*p.1^(-(1/2:ℝ)))*Real.exp (-p.2))

theorem exponentialQuadrantLogKernel_le_majorant {p : ℝ × ℝ}
    (hq : 0 < p.1) (hr : 0 < p.2) :
    exponentialQuadrantLogKernel p ≤ exponentialQuadrantLogMajorant p := by
  have h := mul_le_mul_of_nonneg_left (abs_log_add_le_half_inverse hq hr)
    (Real.exp_nonneg (-p.1-p.2))
  calc
    _ ≤ Real.exp (-p.1-p.2)*(p.1+p.2+2*p.1^(-(1/2:ℝ))) := h
    _ = _ := by
      rw [show -p.1-p.2= -p.1+(-p.2) by ring,Real.exp_add]
      unfold exponentialQuadrantLogMajorant
      ring

theorem integrable_exponentialQuadrantLogMajorant :
    Integrable exponentialQuadrantLogMajorant (positiveExponentialMeasure.prod positiveExponentialMeasure) :=
  ((integrable_positive_exp_first.mul_prod integrable_positive_exp_neg).add
    (integrable_positive_exp_neg.mul_prod integrable_positive_exp_first)).add
      ((integrable_positive_exp_half_inverse.mul_prod integrable_positive_exp_neg).const_mul 2)

theorem integral_exponentialQuadrantLogMajorant :
    (∫ p,exponentialQuadrantLogMajorant p ∂positiveExponentialMeasure.prod positiveExponentialMeasure)=
      2+2*Real.sqrt Real.pi := by
  have h₁ := integrable_positive_exp_first.mul_prod integrable_positive_exp_neg
  have h₂ := integrable_positive_exp_neg.mul_prod integrable_positive_exp_first
  have h₃ := (integrable_positive_exp_half_inverse.mul_prod integrable_positive_exp_neg).const_mul 2
  have hAdd := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at hAdd
  unfold exponentialQuadrantLogMajorant
  rw [hAdd]
  have hAdd' := integral_add h₁ h₂
  rw [hAdd',integral_const_mul]
  rw [integral_prod_mul (fun q : ℝ => Real.exp (-q)*q) (fun r : ℝ => Real.exp (-r)),
    integral_prod_mul (fun q : ℝ => Real.exp (-q)) (fun r : ℝ => Real.exp (-r)*r),
    integral_prod_mul (fun q : ℝ => Real.exp (-q)*q^(-(1/2:ℝ))) (fun r : ℝ => Real.exp (-r))]
  rw [integral_positive_exp_first,integral_positive_exp_neg,integral_positive_exp_half_inverse]
  ring

private theorem ae_positive_quadrant :
    ∀ᵐ p : ℝ × ℝ ∂positiveExponentialMeasure.prod positiveExponentialMeasure,0 < p.1 ∧ 0 < p.2 := by
  change ∀ᵐ p : ℝ × ℝ ∂positiveExponentialMeasure.prod positiveExponentialMeasure,
    p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact ⟨hq,hr⟩

theorem integrable_exponentialQuadrantLogKernel :
    Integrable exponentialQuadrantLogKernel (positiveExponentialMeasure.prod positiveExponentialMeasure) := by
  have hMeas : Measurable exponentialQuadrantLogKernel :=
    (Real.measurable_exp.comp (measurable_fst.neg.sub measurable_snd)).mul
      (continuous_abs.measurable.comp (Real.measurable_log.comp (measurable_fst.add measurable_snd)))
  apply integrable_exponentialQuadrantLogMajorant.mono' hMeas.aestronglyMeasurable
  filter_upwards [ae_positive_quadrant] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold exponentialQuadrantLogKernel; positivity)]
  exact exponentialQuadrantLogKernel_le_majorant hp.1 hp.2

theorem integral_exponentialQuadrantLogKernel_le_six :
    (∫ p,exponentialQuadrantLogKernel p ∂positiveExponentialMeasure.prod positiveExponentialMeasure) ≤ 6 := by
  have h := integral_mono_ae integrable_exponentialQuadrantLogKernel integrable_exponentialQuadrantLogMajorant
    (ae_positive_quadrant.mono fun p hp => exponentialQuadrantLogKernel_le_majorant hp.1 hp.2)
  rw [integral_exponentialQuadrantLogMajorant] at h
  have hPi : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [Real.pi_lt_four]⟩
  linarith

theorem integral_exponentialQuadrantLogKernel_le_ten :
    (∫ p,exponentialQuadrantLogKernel p ∂positiveExponentialMeasure.prod positiveExponentialMeasure) ≤ 10 :=
  integral_exponentialQuadrantLogKernel_le_six.trans (by norm_num)

theorem integral_integral_exponential_log_sum_le_ten :
    (∫ q in Ioi (0:ℝ),∫ r in Ioi (0:ℝ),Real.exp (-q-r)*|Real.log (q+r)|) ≤ 10 := by
  have h := integral_exponentialQuadrantLogKernel_le_ten
  rw [integral_prod _ integrable_exponentialQuadrantLogKernel] at h
  exact h

theorem integral_exponentialQuadrant_weight :
    (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2) ∂positiveExponentialMeasure.prod positiveExponentialMeasure)=1 := by
  simp_rw [show ∀ p : ℝ × ℝ, -p.1-p.2= -p.1+(-p.2) by intro p; ring,Real.exp_add]
  rw [integral_prod_mul (fun q : ℝ => Real.exp (-q)) (fun r : ℝ => Real.exp (-r)),
    integral_positive_exp_neg,mul_one]

theorem integrableOn_exponentialQuadrantLogKernel :
    IntegrableOn exponentialQuadrantLogKernel (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))
      ((volume : Measure ℝ).prod volume) := by
  change Integrable exponentialQuadrantLogKernel
    (((volume : Measure ℝ).prod volume).restrict (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)))
  rw [←Measure.prod_restrict]
  exact integrable_exponentialQuadrantLogKernel

private theorem exponential_firstSum_eq (p : ℝ × ℝ) :
    Real.exp (-p.1-p.2)*(p.1+p.2)=
      (Real.exp (-p.1)*p.1)*Real.exp (-p.2)+Real.exp (-p.1)*(Real.exp (-p.2)*p.2) := by
  rw [show -p.1-p.2= -p.1+(-p.2) by ring,Real.exp_add]
  ring

theorem integrable_exponentialQuadrant_firstSum :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*(p.1+p.2))
      (positiveExponentialMeasure.prod positiveExponentialMeasure) := by
  have h := (integrable_positive_exp_first.mul_prod integrable_positive_exp_neg).add
    (integrable_positive_exp_neg.mul_prod integrable_positive_exp_first)
  exact h.congr (Filter.Eventually.of_forall fun p => (exponential_firstSum_eq p).symm)

theorem integral_exponentialQuadrant_firstSum :
    (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2)*(p.1+p.2)
      ∂positiveExponentialMeasure.prod positiveExponentialMeasure)=2 := by
  simp_rw [exponential_firstSum_eq]
  rw [integral_add (integrable_positive_exp_first.mul_prod integrable_positive_exp_neg)
    (integrable_positive_exp_neg.mul_prod integrable_positive_exp_first)]
  rw [integral_prod_mul (fun q : ℝ => Real.exp (-q)*q) (fun r : ℝ => Real.exp (-r)),
    integral_prod_mul (fun q : ℝ => Real.exp (-q)) (fun r : ℝ => Real.exp (-r)*r),
    integral_positive_exp_neg,integral_positive_exp_first]
  norm_num

end
end AggarwalHuang
