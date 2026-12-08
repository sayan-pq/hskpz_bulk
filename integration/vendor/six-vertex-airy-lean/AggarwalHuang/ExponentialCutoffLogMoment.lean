import AggarwalHuang.ExponentialCutoffInverseMoment
import AggarwalHuang.ExponentialLineMajorant

/-! # Logarithmic moments of the cutoff exponential pole weight -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 900000

def exponentialCutoffLogKernel (q : ℝ) : ℝ := exponentialCutoffPoleWeight q*|Real.log q|

theorem integrableOn_exponentialCutoffLogKernel {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn exponentialCutoffLogKernel (Ioi ε) volume := by
  have hCompact : IntegrableOn exponentialCutoffLogKernel (Ioc ε (max ε 1)) volume := by
    have hC : ContinuousOn exponentialCutoffLogKernel (Icc ε (max ε 1)) := by
      have hInv : ContinuousOn (fun q : ℝ => q⁻¹) (Icc ε (max ε 1)) :=
        continuousOn_id.inv₀ fun q (hq : q ∈ Icc ε (max ε 1)) => (hε.trans_le hq.1).ne'
      have hLog : ContinuousOn (fun q : ℝ => |Real.log q|) (Icc ε (max ε 1)) :=
        (continuousOn_id.log (fun q (hq : q ∈ Icc ε (max ε 1)) => (hε.trans_le hq.1).ne')).abs
      have hExp : ContinuousOn (fun q : ℝ => Real.exp (-q)) (Icc ε (max ε 1)) :=
        (Real.continuous_exp.comp continuous_neg).continuousOn
      unfold exponentialCutoffLogKernel exponentialCutoffPoleWeight
      exact (hExp.mul (continuousOn_const.add hInv)).mul hLog
    exact hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hTail : IntegrableOn exponentialCutoffLogKernel (Ioi (max ε 1)) volume := by
    have hFirst : IntegrableOn (fun q : ℝ => Real.exp (-q)*q) (Ioi 0) volume := integrable_positive_exp_first
    have hBase : IntegrableOn (fun q : ℝ => 2*(Real.exp (-q)*q)) (Ioi (max ε 1)) volume :=
      (hFirst.mono_set (fun q hq => zero_lt_one.trans ((le_max_right ε 1).trans_lt hq))).const_mul 2
    apply hBase.mono'
    · have hM : Measurable exponentialCutoffLogKernel := by unfold exponentialCutoffLogKernel exponentialCutoffPoleWeight;fun_prop
      exact hM.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      have hq1 : 1 ≤ q := (le_max_right ε 1).trans hq.le
      have hq0 : 0 < q := zero_lt_one.trans_le hq1
      have hLog : 0 ≤ Real.log q := Real.log_nonneg hq1
      have hInv : q⁻¹ ≤ 1 := (inv_le_one₀ hq0).mpr hq1
      have hLn : Real.log q ≤ q := Real.log_le_self hq0.le
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold exponentialCutoffLogKernel exponentialCutoffPoleWeight;positivity)]
      dsimp only [exponentialCutoffLogKernel,exponentialCutoffPoleWeight]
      rw [abs_of_nonneg hLog]
      have h := mul_le_mul (show 1+q⁻¹ ≤ 2 by linarith only [hInv]) hLn hLog (by norm_num : (0:ℝ) ≤ 2)
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-q))
      nlinarith only [h']
  simpa only [Ioc_union_Ioi_eq_Ioi (le_max_left ε 1)] using hCompact.union hTail

theorem integral_neg_log_div_Ioc {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ q in Ioc ε 1,-Real.log q/q)=(Real.log ε)^2/2 := by
  have hCont : ContinuousOn (fun q : ℝ => -Real.log q/q) (Icc ε 1) :=
    (continuousOn_id.log (fun q (hq : q ∈ Icc ε 1) => (hε.trans_le hq.1).ne')).neg.div continuousOn_id
      (fun q (hq : q ∈ Icc ε 1) => (hε.trans_le hq.1).ne')
  have hD (q : ℝ) (hq : q ∈ Set.uIcc ε 1) :
      HasDerivAt (fun q : ℝ => -(Real.log q)^2/2) (-Real.log q/q) q := by
    have hq0 : 0 < q := hε.trans_le ((Set.uIcc_of_le hε1 ▸ hq).1)
    convert (((Real.hasDerivAt_log hq0.ne').pow 2).neg.div_const 2) using 1; dsimp only [Nat.cast_ofNat,pow_one]; ring
  rw [←intervalIntegral.integral_of_le hε1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hCont.intervalIntegrable_of_Icc hε1)]
  simp only [Real.log_one,zero_pow (by norm_num : (2:ℕ) ≠ 0),neg_zero,zero_div,zero_sub,neg_div,neg_neg]

theorem integral_exponentialCutoffLogKernel_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ q in Ioi ε,exponentialCutoffLogKernel q) ≤ 6+(Real.log ε)^2 := by
  have hI := integrableOn_exponentialCutoffLogKernel hε
  have hSmallI := hI.mono_set (show Ioc ε 1 ⊆ Ioi ε from Ioc_subset_Ioi_self)
  have hTailI := hI.mono_set (show Ioi (1 : ℝ) ⊆ Ioi ε from Ioi_subset_Ioi hε1)
  have hLogNonpos : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  let M : ℝ → ℝ := fun q => -Real.log q+(-Real.log q/q)
  have hCM : ContinuousOn M (Icc ε 1) := by
    have hLog := continuousOn_id.log (fun q (hq : q ∈ Icc ε 1) => (hε.trans_le hq.1).ne')
    exact hLog.neg.add (hLog.neg.div continuousOn_id (fun q hq => (hε.trans_le hq.1).ne'))
  have hMI : IntegrableOn M (Ioc ε 1) := hCM.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hPoint (q : ℝ) (hq : q ∈ Ioc ε 1) : exponentialCutoffLogKernel q ≤ M q := by
    have hq0 : 0 < q := hε.trans hq.1
    have hLog : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq.2
    have hExp : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq0.le)
    have hN : 0 ≤ (1+q⁻¹)*(-Real.log q) := mul_nonneg (by positivity) (neg_nonneg.mpr hLog)
    have h := mul_le_of_le_one_left hN hExp
    dsimp only [exponentialCutoffLogKernel,exponentialCutoffPoleWeight,M]
    rw [abs_of_nonpos hLog]
    convert h using 1 <;> ring
  have hSmallB : (∫ q in Ioc ε 1,exponentialCutoffLogKernel q) ≤ -Real.log ε+(Real.log ε)^2/2 := by
    have hNegLogI : IntegrableOn (fun q : ℝ => -Real.log q) (Ioc ε 1) :=
      ((continuousOn_id.log (fun q (hq : q ∈ Icc ε 1) => (hε.trans_le hq.1).ne')).neg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hDivI : IntegrableOn (fun q : ℝ => -Real.log q/q) (Ioc ε 1) :=
      (((continuousOn_id.log (fun q (hq : q ∈ Icc ε 1) => (hε.trans_le hq.1).ne')).neg.div continuousOn_id
        (fun q hq => (hε.trans_le hq.1).ne')).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hNegB : (∫ q in Ioc ε 1,-Real.log q) ≤ -Real.log ε := by
      have hConstI : IntegrableOn (fun _ : ℝ => -Real.log ε) (Ioc ε 1) := integrableOn_const (by simp [Real.volume_Ioc])
      have h := integral_mono_ae hNegLogI hConstI ((ae_restrict_mem measurableSet_Ioc).mono fun q hq => by
        have hLog := Real.log_le_log hε hq.1.le
        linarith only [hLog])
      rw [setIntegral_const,Real.volume_real_Ioc_of_le hε1,smul_eq_mul] at h
      have hLen : 1-ε ≤ 1 := by linarith only [hε]
      exact h.trans (mul_le_of_le_one_left (neg_nonneg.mpr hLogNonpos) hLen)
    have h := integral_mono_ae hSmallI hMI ((ae_restrict_mem measurableSet_Ioc).mono hPoint)
    change _ ≤ ∫ q in Ioc ε 1,(-Real.log q)+(-Real.log q/q) at h
    rw [integral_add hNegLogI hDivI,integral_neg_log_div_Ioc hε hε1] at h
    exact h.trans (add_le_add_left hNegB _)
  have hTailB : (∫ q in Ioi (1:ℝ),exponentialCutoffLogKernel q) ≤ 2 := by
    have hBase : IntegrableOn (fun q : ℝ => 2*(Real.exp (-q)*q)) (Ioi 0) volume := integrable_positive_exp_first.const_mul 2
    have hComp : ∀ q ∈ Ioi (1:ℝ),exponentialCutoffLogKernel q ≤ 2*(Real.exp (-q)*q) := by
      intro q hq
      have hq0 : 0 < q := zero_lt_one.trans hq
      have hLog : 0 ≤ Real.log q := Real.log_nonneg hq.le
      have hInv : q⁻¹ ≤ 1 := (inv_le_one₀ hq0).mpr hq.le
      have hLn := Real.log_le_self hq0.le
      dsimp only [exponentialCutoffLogKernel,exponentialCutoffPoleWeight]
      rw [abs_of_nonneg hLog]
      have h := mul_le_mul (show 1+q⁻¹ ≤ 2 by linarith only [hInv]) hLn hLog (by norm_num : (0:ℝ) ≤ 2)
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-q))
      nlinarith only [h']
    have h := integral_mono_ae hTailI (hBase.mono_set (fun (q : ℝ) (hq : q ∈ Ioi (1:ℝ)) => by change 0 < q; exact zero_lt_one.trans hq))
      ((ae_restrict_mem measurableSet_Ioi).mono hComp)
    have hSubset : Ioi (1:ℝ) ⊆ Ioi 0 := by
      intro q hq
      change 0 < q
      exact zero_lt_one.trans hq
    have hDom := setIntegral_mono_set hBase
      ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by change 0 < q at hq; positivity) (show Ioi (1 : ℝ) ≤ᵐ[volume] Ioi 0 from ae_of_all _ fun q hq => hSubset hq)
    have hFull : (∫ q in Ioi (0:ℝ),2*(Real.exp (-q)*q))=2 := by
      rw [integral_const_mul]
      change 2*(∫ q,Real.exp (-q)*q ∂positiveExponentialMeasure)=2
      rw [integral_positive_exp_first,mul_one]
    exact h.trans (hDom.trans_eq hFull)
  rw [←Ioc_union_Ioi_eq_Ioi hε1,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hSmallI hTailI]
  nlinarith only [hSmallB,hTailB,sq_nonneg (Real.log ε+1)]

end
end AggarwalHuang
