import AggarwalHuang.ExponentialQuarticPoleMoment
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Actual logarithmic cutoff moments with half-speed exponential decay -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

def halfExponentialQuarticPoleWeight (q : ℝ) : ℝ := Real.exp (-q/2)*(1+q⁻¹)*(1+q)^4

theorem halfExponentialQuarticPoleWeight_le_scaled {q : ℝ} (hq : 0 < q) :
    halfExponentialQuarticPoleWeight q ≤ 16*exponentialQuarticPoleWeight ((1/2)*q) := by
  have hPole : 1+q⁻¹ ≤ 1+((1/2:ℝ)*q)⁻¹ := by
    rw [mul_inv_rev]
    norm_num
    linarith only [inv_nonneg.mpr hq.le]
  have hPoly : (1+q)^4 ≤ 16*(1+(1/2:ℝ)*q)^4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+q)
      (show 1+q ≤ 2*(1+(1/2:ℝ)*q) by linarith only []) 4
    simpa only [mul_pow,show (2:ℝ)^4=16 by norm_num] using h
  have h := mul_le_mul hPole hPoly (by positivity : 0 ≤ (1+q)^4)
    (by positivity : 0 ≤ 1+((1/2:ℝ)*q)⁻¹)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-q/2))
  dsimp only [halfExponentialQuarticPoleWeight,exponentialQuarticPoleWeight]
  rw [show -((1/2:ℝ)*q)= -q/2 by ring]
  convert h' using 1 <;> ring

theorem halfExponentialQuarticPoleWeight_nonneg {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ halfExponentialQuarticPoleWeight q := by unfold halfExponentialQuarticPoleWeight;positivity

theorem halfExponentialQuarticPoleWeight_integrable_integral_le {ε : ℝ}
    (hε : 0 < ε) (hεOne : ε ≤ 1) :
    IntegrableOn halfExponentialQuarticPoleWeight (Ioi ε) volume ∧
      (∫ q in Ioi ε,halfExponentialQuarticPoleWeight q) ≤ 2912-32*Real.log ε := by
  have hHalf : 0 < (1/2:ℝ)*ε := by positivity
  have hBase := integrableOn_exponentialQuarticPoleWeight hHalf
  have hComp := (integrableOn_Ioi_comp_mul_left_iff exponentialQuarticPoleWeight ε
    (a:=(1/2:ℝ)) (by norm_num)).mpr hBase
  have hM : Measurable halfExponentialQuarticPoleWeight := by
    unfold halfExponentialQuarticPoleWeight;fun_prop
  have hI : IntegrableOn halfExponentialQuarticPoleWeight (Ioi ε) volume := by
    apply (hComp.const_mul 16).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le)]
    exact halfExponentialQuarticPoleWeight_le_scaled (hε.trans hq)
  refine ⟨hI,?_⟩
  have hCompare := integral_mono_ae hI (hComp.const_mul 16)
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => halfExponentialQuarticPoleWeight_le_scaled (hε.trans hq))
  rw [integral_const_mul,integral_comp_mul_left_Ioi exponentialQuarticPoleWeight ε (by norm_num : (0:ℝ)<1/2)] at hCompare
  simp only [smul_eq_mul,show ((1/2:ℝ)⁻¹)=2 by norm_num] at hCompare
  have hMoment := integral_exponentialQuarticPoleWeight_le hHalf (by linarith only [hεOne])
  have hLog : Real.log ((1/2:ℝ)*ε)=Real.log ε-Real.log 2 := by
    rw [show (1/2:ℝ)*ε=ε/2 by ring,Real.log_div hε.ne' (by norm_num)]
  rw [hLog] at hMoment
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  linarith only [hCompare,hMoment,hLog2]

theorem halfExponentialQuarticPoleWeight_integral_le_log {P : ℝ} (hP : 2 ≤ P) :
    (∫ q in Ioi ((P^2)⁻¹),halfExponentialQuarticPoleWeight q) ≤ 6000*Real.log P := by
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    nlinarith only [hP,sq_nonneg (P-2)]
  have h := (halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1).2
  rw [Real.log_inv,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hHalf : (1/2:ℝ) ≤ Real.log P := by
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hP₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
    norm_num at h₂
    linarith only [h₂,hP₂]
  linarith only [h,hHalf]

end
end AggarwalHuang
