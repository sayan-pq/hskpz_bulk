import AggarwalHuang.ExponentialQuadrantLogIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit logarithmic moments for cutoff exponential pole weights

The reciprocal singularity contributes one logarithm of the cutoff.
The second moment remains bounded by its full gamma integral.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

def exponentialCutoffPoleWeight (q : ℝ) : ℝ := Real.exp (-q)*(1+q⁻¹)

theorem integrableOn_exp_neg_mul_inv_Ioi {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun q : ℝ => Real.exp (-q)*q⁻¹) (Ioi ε) volume := by
  have hCompact : IntegrableOn (fun q : ℝ => Real.exp (-q)*q⁻¹) (Ioc ε (max ε 1)) volume := by
    have hC : ContinuousOn (fun q : ℝ => Real.exp (-q)*q⁻¹) (Icc ε (max ε 1)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_id.inv₀ fun q hq => (hε.trans_le hq.1).ne')
    exact hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hTail : IntegrableOn (fun q : ℝ => Real.exp (-q)*q⁻¹) (Ioi (max ε 1)) volume := by
    apply (integrableOn_exp_neg_Ioi (max ε 1)).mono'
    · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_id.inv₀ fun q hq => (hε.trans ((le_max_left _ _).trans_lt hq)).ne')).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      have hq1 : 1 ≤ q := (le_max_right _ _).trans hq.le
      have hq0 : 0 < q := zero_lt_one.trans_le hq1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr hq0.le))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((inv_le_one₀ hq0).mpr hq1) (Real.exp_nonneg (-q))
  simpa only [Ioc_union_Ioi_eq_Ioi (le_max_left ε 1)] using hCompact.union hTail

theorem integral_exp_neg_mul_inv_Ioi_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ q in Ioi ε,Real.exp (-q)*q⁻¹) ≤ 1-Real.log ε := by
  have hI := integrableOn_exp_neg_mul_inv_Ioi hε
  have hIoc := hI.mono_set (show Ioc ε 1 ⊆ Ioi ε from Ioc_subset_Ioi_self)
  have hIoi := hI.mono_set (show Ioi (1 : ℝ) ⊆ Ioi ε from Ioi_subset_Ioi hε1)
  have hInvCont : ContinuousOn (fun q : ℝ => q⁻¹) (Icc ε 1) :=
    continuousOn_id.inv₀ (fun q (hq : q ∈ Icc ε 1) => (hε.trans_le hq.1).ne')
  have hInv : IntegrableOn (fun q : ℝ => q⁻¹) (Ioc ε 1) volume :=
    hInvCont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hSmall : (∫ q in Ioc ε 1,Real.exp (-q)*q⁻¹) ≤ -Real.log ε := by
    have h := integral_mono_ae hIoc hInv ((ae_restrict_mem measurableSet_Ioc).mono fun q hq => by
      have hq0 : 0 < q := hε.trans hq.1
      have hExp : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hq0])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (inv_nonneg.mpr hq0.le))
    have hInvIntegral : (∫ q in Ioc ε 1,q⁻¹)= -Real.log ε := by
      rw [←intervalIntegral.integral_of_le hε1,integral_inv_of_pos hε (by norm_num),one_div,Real.log_inv]
    exact h.trans_eq hInvIntegral
  have hLarge : (∫ q in Ioi 1,Real.exp (-q)*q⁻¹) ≤ 1 := by
    have h := integral_mono_ae hIoi (integrableOn_exp_neg_Ioi 1)
      ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
        have hq0 : 0 < q := zero_lt_one.trans hq
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          ((inv_le_one₀ hq0).mpr hq.le) (Real.exp_nonneg (-q)))
    exact h.trans ((integral_exp_neg_Ioi (1:ℝ)).le.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  rw [←Ioc_union_Ioi_eq_Ioi hε1,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc hIoi]
  linarith only [hSmall,hLarge]

theorem integrableOn_exponentialCutoffPoleWeight {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn exponentialCutoffPoleWeight (Ioi ε) volume := by
  have h := (integrableOn_exp_neg_Ioi ε).add (integrableOn_exp_neg_mul_inv_Ioi hε)
  have hEq : exponentialCutoffPoleWeight=(fun q : ℝ => Real.exp (-q)+Real.exp (-q)*q⁻¹) := by
    funext q
    unfold exponentialCutoffPoleWeight
    ring
  rw [hEq]
  exact h

theorem integral_exponentialCutoffPoleWeight_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ q in Ioi ε,exponentialCutoffPoleWeight q) ≤ 2-Real.log ε := by
  have hEq (q : ℝ) : exponentialCutoffPoleWeight q=Real.exp (-q)+Real.exp (-q)*q⁻¹ := by
    unfold exponentialCutoffPoleWeight
    ring
  simp_rw [hEq]
  rw [integral_add (integrableOn_exp_neg_Ioi ε) (integrableOn_exp_neg_mul_inv_Ioi hε),integral_exp_neg_Ioi]
  have hExp : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hε])
  linarith only [hExp,integral_exp_neg_mul_inv_Ioi_le hε hε1]

theorem integrable_positive_exp_second :
    Integrable (fun q : ℝ => Real.exp (-q)*q^2) positiveExponentialMeasure := by
  simpa only [positiveExponentialMeasure, IntegrableOn, show (3:ℝ)-1=2 by norm_num,Real.rpow_two] using
    (Real.GammaIntegral_convergent (s := 3) (by norm_num))

theorem integral_positive_exp_second :
    (∫ q : ℝ,Real.exp (-q)*q^2 ∂positiveExponentialMeasure)=2 := by
  have h := Real.Gamma_eq_integral (s := 3) (by norm_num)
  simpa only [positiveExponentialMeasure, IntegrableOn, show (3:ℝ)-1=2 by norm_num,Real.rpow_two,Real.Gamma_ofNat_eq_factorial,
    Nat.factorial_two,Nat.cast_ofNat] using h.symm


theorem exponentialCutoffPoleWeight_mul_sq (q : ℝ) :
    exponentialCutoffPoleWeight q*q^2=Real.exp (-q)*q^2+Real.exp (-q)*q := by
  unfold exponentialCutoffPoleWeight
  by_cases hq : q=0
  · simp [hq]
  · field_simp [hq]

theorem integrableOn_exponentialCutoffPoleWeight_second {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun q : ℝ => exponentialCutoffPoleWeight q*q^2) (Ioi ε) volume := by
  have h0 : IntegrableOn (fun q : ℝ => Real.exp (-q)*q^2+Real.exp (-q)*q) (Ioi (0:ℝ)) volume :=
    integrable_positive_exp_second.add integrable_positive_exp_first
  have h := h0.mono_set (show Ioi ε ⊆ Ioi (0:ℝ) from fun q hq => hε.trans hq)
  simpa only [exponentialCutoffPoleWeight_mul_sq,Pi.add_apply] using h

theorem integral_exponentialCutoffPoleWeight_second_le {ε : ℝ} (hε : 0 < ε) :
    (∫ q in Ioi ε,exponentialCutoffPoleWeight q*q^2) ≤ 3 := by
  let F (q : ℝ) := Real.exp (-q)*q^2+Real.exp (-q)*q
  have hI : IntegrableOn F (Ioi (0:ℝ)) volume :=
    integrable_positive_exp_second.add integrable_positive_exp_first
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F :=
    (ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
      add_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
        (mul_nonneg (Real.exp_nonneg _) hq.le)
  have h := setIntegral_mono_set hI hNonneg
    (Filter.Eventually.of_forall fun q (hq : q ∈ Ioi ε) => hε.trans hq)
  have hFull : (∫ q in Ioi (0:ℝ),F q)=3 := by
    change (∫ q : ℝ,Real.exp (-q)*q^2+Real.exp (-q)*q ∂positiveExponentialMeasure)=3
    rw [integral_add integrable_positive_exp_second integrable_positive_exp_first,
      integral_positive_exp_second,integral_positive_exp_first]
    norm_num
  simp_rw [exponentialCutoffPoleWeight_mul_sq]
  exact h.trans_eq hFull

end
end AggarwalHuang
