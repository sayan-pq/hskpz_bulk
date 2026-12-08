import AggarwalHuang.ExponentialCutoffShiftedLogMoment
import AggarwalHuang.ExponentialQuarticPoleMoment

/-! # Polynomial moments of shifted logarithmic cutoff weights -/

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

def exponentialCutoffShiftedLogCubicWeight (a q : ℝ) : ℝ :=
  exponentialCutoffPoleWeight q*(1+q)^3*(1+|Real.log (|q-a|)|)

theorem exponentialCutoffShiftedLogCubicWeight_nonneg {a q : ℝ} (hq : 0 ≤ q) :
    0 ≤ exponentialCutoffShiftedLogCubicWeight a q := by
  unfold exponentialCutoffShiftedLogCubicWeight exponentialCutoffPoleWeight
  positivity

private theorem shiftedLogCubic_majorant {a q : ℝ} (ha : 0 ≤ a) (haOne : a ≤ 1)
    (hq : 0 < q) :
    exponentialCutoffShiftedLogCubicWeight a q ≤
      27*exponentialCutoffPoleWeight q+
      27*(exponentialCutoffPoleWeight q*|Real.log (|q-a|)|)+
      32*(Real.exp (-q)*q^4) := by
  have hw : 0 ≤ exponentialCutoffPoleWeight q := by
    unfold exponentialCutoffPoleWeight
    positivity
  have hL : 0 ≤ |Real.log (|q-a|)| := abs_nonneg _
  by_cases hSmall : q ≤ 2
  · have hCube : (1+q)^3 ≤ 27 := by
      have h := pow_le_pow_left₀ (by linarith only [hq] : 0 ≤ 1+q)
        (by linarith only [hSmall] : 1+q ≤ 3) 3
      norm_num at h
      exact h
    have h := mul_le_mul_of_nonneg_left hCube hw
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 1+|Real.log (|q-a|)| by positivity)
    unfold exponentialCutoffShiftedLogCubicWeight
    nlinarith only [h',mul_nonneg (Real.exp_nonneg (-q)) (pow_nonneg hq.le 4)]
  · have hBig : 2 < q := lt_of_not_ge hSmall
    have hDiff : 1 < q-a := by linarith only [hBig,haOne]
    have hLogPos : 0 ≤ Real.log (q-a) := Real.log_nonneg hDiff.le
    have hLog : |Real.log (|q-a|)| ≤ q := by
      rw [abs_of_pos (by linarith only [hDiff] : 0 < q-a),abs_of_nonneg hLogPos]
      exact (Real.log_le_sub_one_of_pos (by linarith only [hDiff])).trans
        (by linarith only [ha])
    have hInv : q⁻¹ ≤ 1 := (inv_le_one₀ hq).mpr (by linarith only [hBig])
    have hWeight : exponentialCutoffPoleWeight q ≤ 2*Real.exp (-q) := by
      unfold exponentialCutoffPoleWeight
      nlinarith only [mul_le_mul_of_nonneg_left hInv (Real.exp_nonneg (-q))]
    have hCube : (1+q)^3 ≤ 8*q^3 := by
      have h := pow_le_pow_left₀ (by linarith only [hq] : 0 ≤ 1+q)
        (by linarith only [hBig] : 1+q ≤ 2*q) 3
      convert h using 1; ring
    have hPoly : (1+q)^3*(1+|Real.log (|q-a|)|) ≤ 16*q^4 := by
      have h := mul_le_mul hCube (show 1+|Real.log (|q-a|)| ≤ 2*q by linarith only [hLog,hBig])
        (show 0 ≤ 1+|Real.log (|q-a|)| by positivity) (show 0 ≤ 8*q^3 by positivity)
      nlinarith only [h]
    have hBound := mul_le_mul hWeight hPoly
      (show 0 ≤ (1+q)^3*(1+|Real.log (|q-a|)|) by positivity)
      (show 0 ≤ 2*Real.exp (-q) by positivity)
    unfold exponentialCutoffShiftedLogCubicWeight
    nlinarith only [hBound,hw,mul_nonneg hw hL]

private theorem cubic_moment_of_shifted_log_moment {ε a : ℝ}
    (hε : 0 < ε) (hεOne : ε ≤ 1) (ha : 0 ≤ a) (haOne : a ≤ 1)
    (hShift : IntegrableOn (fun q => exponentialCutoffPoleWeight q*|Real.log (|q-a|)|) (Ioi ε) volume)
    (hShiftB : (∫ q in Ioi ε,exponentialCutoffPoleWeight q*|Real.log (|q-a|)|) ≤
      1000000*(1+|Real.log ε|)^2) :
    IntegrableOn (exponentialCutoffShiftedLogCubicWeight a) (Ioi ε) volume ∧
      (∫ q in Ioi ε,exponentialCutoffShiftedLogCubicWeight a q) ≤
        50000000*(1+|Real.log ε|)^2 := by
  have hw := integrableOn_exponentialCutoffPoleWeight hε
  have hFourthFull : IntegrableOn (fun q : ℝ => Real.exp (-q)*q^4) (Ioi (0:ℝ)) volume :=
    integrable_positive_exp_nat_power 4
  have hFourth : IntegrableOn (fun q : ℝ => Real.exp (-q)*q^4) (Ioi ε) volume :=
    hFourthFull.mono_set (fun q hq => hε.trans hq)
  let M (q : ℝ) := 27*exponentialCutoffPoleWeight q+
    27*(exponentialCutoffPoleWeight q*|Real.log (|q-a|)|)+32*(Real.exp (-q)*q^4)
  have hM : IntegrableOn M (Ioi ε) volume :=
    ((hw.const_mul 27).add (hShift.const_mul 27)).add (hFourth.const_mul 32)
  have hMeas : Measurable (exponentialCutoffShiftedLogCubicWeight a) := by
    unfold exponentialCutoffShiftedLogCubicWeight exponentialCutoffPoleWeight
    fun_prop
  have hPoint (q : ℝ) (hq : q ∈ Ioi ε) : exponentialCutoffShiftedLogCubicWeight a q ≤ M q :=
    shiftedLogCubic_majorant ha haOne (hε.trans hq)
  have hI : IntegrableOn (exponentialCutoffShiftedLogCubicWeight a) (Ioi ε) volume :=
    hM.mono' hMeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
      rw [Real.norm_eq_abs,abs_of_nonneg (exponentialCutoffShiftedLogCubicWeight_nonneg (hε.trans hq).le)]
      exact hPoint q hq)
  refine ⟨hI,?_⟩
  have hBound := integral_mono_ae hI hM ((ae_restrict_mem measurableSet_Ioi).mono hPoint)
  have hFourthB : (∫ q in Ioi ε,Real.exp (-q)*q^4) ≤ 24 := by
    have h := setIntegral_mono_set hFourthFull
      (ae_of_all _ fun q => mul_nonneg (Real.exp_nonneg (-q)) (by positivity : 0 ≤ q^4))
      (ae_of_all _ fun q (hq : q ∈ Ioi ε) => mem_Ioi.mpr (hε.trans (mem_Ioi.mp hq)))
    have hFull : (∫ q in Ioi (0:ℝ),Real.exp (-q)*q^4)=24 := by
      simpa [positiveExponentialMeasure, Nat.factorial] using integral_positive_exp_nat_power 4
    exact h.trans_eq hFull
  have hIntM : (∫ q in Ioi ε,M q)=
      27*(∫ q in Ioi ε,exponentialCutoffPoleWeight q)+
      27*(∫ q in Ioi ε,exponentialCutoffPoleWeight q*|Real.log (|q-a|)|)+
      32*(∫ q in Ioi ε,Real.exp (-q)*q^4) := by
    have h01 := integral_add (hw.const_mul 27) (hShift.const_mul 27)
    have h012 := integral_add ((hw.const_mul 27).add (hShift.const_mul 27)) (hFourth.const_mul 32)
    simp only [Pi.add_apply] at h01 h012
    dsimp only [M]
    rw [h012,h01]
    simp only [integral_const_mul]
  rw [hIntM] at hBound
  have hLog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hεOne
  have hAbs : |Real.log ε|= -Real.log ε := abs_of_nonpos hLog
  have hwB := integral_exponentialCutoffPoleWeight_le hε hεOne
  nlinarith only [hBound,hwB,hShiftB,hFourthB,hAbs,abs_nonneg (Real.log ε),sq_nonneg (|Real.log ε|)]

theorem exponentialCutoff_shiftedLog_cubic_integrable_integral_le {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hεa : ε ≤ a) (haScale : a ≤ 2000*ε) (haOne : a ≤ 1) :
    IntegrableOn (exponentialCutoffShiftedLogCubicWeight a) (Ioi ε) volume ∧
      (∫ q in Ioi ε,exponentialCutoffShiftedLogCubicWeight a q) ≤
        50000000*(1+|Real.log ε|)^2 := by
  obtain ⟨hI,hB⟩ := exponentialCutoff_shiftedLog_integrable_integral_le hε ha hεa haScale haOne
  exact cubic_moment_of_shifted_log_moment hε (hεa.trans haOne) ha.le haOne hI hB

theorem exponentialCutoff_log_cubic_integrable_integral_le {ε : ℝ}
    (hε : 0 < ε) (hεOne : ε ≤ 1) :
    IntegrableOn (exponentialCutoffShiftedLogCubicWeight 0) (Ioi ε) volume ∧
      (∫ q in Ioi ε,exponentialCutoffShiftedLogCubicWeight 0 q) ≤
        50000000*(1+|Real.log ε|)^2 := by
  have hI : IntegrableOn (fun q => exponentialCutoffPoleWeight q*|Real.log (|q-0|)|) (Ioi ε) volume := by
    simp only [sub_zero, Real.log_abs]
    exact integrableOn_exponentialCutoffLogKernel hε
  have hB : (∫ q in Ioi ε,exponentialCutoffPoleWeight q*|Real.log (|q-0|)|) ≤
      1000000*(1+|Real.log ε|)^2 := by
    have h := integral_exponentialCutoffLogKernel_le hε hεOne
    simp only [exponentialCutoffLogKernel] at h
    simp only [sub_zero,Real.log_abs]
    nlinarith only [h,sq_abs (Real.log ε),sq_nonneg (|Real.log ε|),abs_nonneg (Real.log ε)]
  exact cubic_moment_of_shifted_log_moment hε hεOne (by norm_num) (by norm_num) hI hB

end
end AggarwalHuang
