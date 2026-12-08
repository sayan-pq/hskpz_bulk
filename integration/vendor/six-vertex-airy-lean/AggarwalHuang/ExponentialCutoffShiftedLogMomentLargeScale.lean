import AggarwalHuang.ExponentialCutoffShiftedLogMoment

/-! # Shifted logarithmic pole moments across a larger fixed phase annulus -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem exponentialCutoff_shiftedLog_integrable_integral_le_twenty_thousand {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hεa : ε ≤ a) (haScale : a ≤ 20000*ε) (haOne : a ≤ 1) :
    let F : ℝ → ℝ := fun q => exponentialCutoffPoleWeight q*|Real.log (|q-a|)|
    IntegrableOn F (Ioi ε) volume ∧
      (∫ q in Ioi ε,F q) ≤ 10000000*(1+|Real.log ε|)^2 := by
  intro F
  let L : ℝ → ℝ := fun q => |Real.log (|q-a|)|
  have hε1 : ε ≤ 1 := hεa.trans haOne
  have hLogε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hLoga : Real.log a ≤ 0 := Real.log_nonpos ha.le haOne
  have hLogCompare : |Real.log a| ≤ |Real.log ε| := by
    rw [abs_of_nonpos hLoga,abs_of_nonpos hLogε]
    exact neg_le_neg (Real.log_le_log hε hεa)
  have hFM : Measurable F := by dsimp only [F,exponentialCutoffPoleWeight];fun_prop
  have hLI : IntegrableOn L (Ioc 0 (2*a)) volume := integrableOn_abs_log_sub_Ioc ha.le
  have hLB : (∫ q in Ioc 0 (2*a),L q) ≤ a*(2*|Real.log a|+54) := integral_abs_log_sub_Ioc_le_scaled ha
  have hNearSub : Ioc ε (2*a) ⊆ Ioc 0 (2*a) := fun q hq => ⟨hε.trans hq.1,hq.2⟩
  have hNearMajor : IntegrableOn (fun q => (2/ε)*L q) (Ioc ε (2*a)) volume :=
    (hLI.mono_set hNearSub).const_mul (2/ε)
  have hNearPoint (q : ℝ) (hq : q ∈ Ioc ε (2*a)) : F q ≤ (2/ε)*L q := by
    have hq0 : 0 < q := hε.trans hq.1
    have hExp : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq0.le)
    have hInv : q⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hq.1.le
    have hInvOne : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have hWeight : exponentialCutoffPoleWeight q ≤ 2/ε := by
      dsimp only [exponentialCutoffPoleWeight]
      have h := mul_le_of_le_one_left (show 0 ≤ 1+q⁻¹ by positivity) hExp
      have hLast : 1+q⁻¹ ≤ 2/ε := by rw [div_eq_mul_inv];linarith only [hInv,hInvOne]
      exact h.trans hLast
    exact mul_le_mul_of_nonneg_right hWeight (abs_nonneg _)
  have hNearI : IntegrableOn F (Ioc ε (2*a)) volume := hNearMajor.mono' hFM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun q hq => by
      have hq0 : 0 < q := hε.trans hq.1
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [F,exponentialCutoffPoleWeight];positivity)]
      exact hNearPoint q hq)
  have hNearB : (∫ q in Ioc ε (2*a),F q) ≤ 40000*(2*|Real.log ε|+54) := by
    have h := integral_mono_ae hNearI hNearMajor ((ae_restrict_mem measurableSet_Ioc).mono hNearPoint)
    rw [integral_const_mul] at h
    have hLNear := (setIntegral_mono_set hLI (ae_of_all _ fun q => abs_nonneg (Real.log |q-a|)) (ae_of_all _ fun _ hq => hNearSub hq)).trans hLB
    have h2 := mul_le_mul_of_nonneg_left hLNear (by positivity : 0 ≤ 2/ε)
    have hFactor : (2/ε)*a ≤ 40000 := by rw [div_mul_eq_mul_div];apply (div_le_iff₀ hε).mpr; nlinarith only [haScale]
    have hTerm : 0 ≤ 2*|Real.log a|+54 := by positivity
    have h3 := mul_le_mul_of_nonneg_right hFactor hTerm
    have h4 := mul_le_mul_of_nonneg_left (show 2*|Real.log a|+54 ≤ 2*|Real.log ε|+54 by linarith only [hLogCompare])
      (by norm_num : (0:ℝ) ≤ 40000)
    exact h.trans (h2.trans (by nlinarith only [h3,h4]))
  let M : ℝ → ℝ := fun q => exponentialCutoffLogKernel q+2*exponentialCutoffPoleWeight q
  have hMI : IntegrableOn M (Ioi ε) volume :=
    (integrableOn_exponentialCutoffLogKernel hε).add ((integrableOn_exponentialCutoffPoleWeight hε).const_mul 2)
  have hMNonneg : ∀ q ∈ Ioi ε,0 ≤ M q := by
    intro q hq
    have hq0 : 0 < q := hε.trans hq
    dsimp only [M,exponentialCutoffLogKernel,exponentialCutoffPoleWeight]
    positivity
  have hFarSub : Ioi (2*a) ⊆ Ioi ε := by intro q hq;change 2*a < q at hq;change ε < q;linarith only [hq,hεa,ha]
  have hFarPoint (q : ℝ) (hq : q ∈ Ioi (2*a)) : F q ≤ M q := by
    have hq0 : 0 < q := by change 2*a < q at hq;linarith only [hq,ha]
    have hDiff : 0 < q-a := by change 2*a < q at hq;linarith only [hq,ha]
    have hLow : q/2 ≤ q-a := by change 2*a < q at hq;linarith only [hq]
    have hHigh : q-a ≤ q := by linarith only [ha]
    have hLogsLow := Real.log_le_log (by positivity : 0 < q/2) hLow
    rw [Real.log_div hq0.ne' (by norm_num : (2:ℝ) ≠ 0)] at hLogsLow
    have hLogsHigh := Real.log_le_log hDiff hHigh
    have hLogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hLogTwoB : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
    have hLogBound : |Real.log (q-a)| ≤ |Real.log q|+2 := by
      rw [abs_le]
      constructor
      · linarith only [hLogsLow,hLogTwoB,(abs_le.mp (le_refl |Real.log q|)).1]
      · linarith only [hLogsHigh,le_abs_self (Real.log q)]
    dsimp only [F,M,exponentialCutoffLogKernel,L]
    rw [abs_of_pos hDiff]
    have hW : 0 ≤ exponentialCutoffPoleWeight q := by unfold exponentialCutoffPoleWeight;positivity
    have h := mul_le_mul_of_nonneg_left hLogBound hW
    nlinarith only [h]
  have hFarI : IntegrableOn F (Ioi (2*a)) volume := (hMI.mono_set hFarSub).mono' hFM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
      have hq0 : 0 < q := hε.trans (hFarSub hq)
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [F,exponentialCutoffPoleWeight];positivity)]
      exact hFarPoint q hq)
  have hFarB : (∫ q in Ioi (2*a),F q) ≤ 6+(Real.log ε)^2+2*(2-Real.log ε) := by
    have h := integral_mono_ae hFarI (hMI.mono_set hFarSub) ((ae_restrict_mem measurableSet_Ioi).mono hFarPoint)
    have hSubB := setIntegral_mono_set hMI ((ae_restrict_mem measurableSet_Ioi).mono hMNonneg) (ae_of_all _ fun _ hq => hFarSub hq)
    have hTotal : (∫ q in Ioi ε,M q) ≤ 6+(Real.log ε)^2+2*(2-Real.log ε) := by
      dsimp only [M]
      rw [integral_add (integrableOn_exponentialCutoffLogKernel hε) ((integrableOn_exponentialCutoffPoleWeight hε).const_mul 2),integral_const_mul]
      exact add_le_add (integral_exponentialCutoffLogKernel_le hε hε1)
        (mul_le_mul_of_nonneg_left (integral_exponentialCutoffPoleWeight_le hε hε1) (by norm_num))
    exact h.trans (hSubB.trans hTotal)
  have hOrder : ε ≤ 2*a := by linarith only [hεa,ha]
  have hUnion : Ioc ε (2*a) ∪ Ioi (2*a)=Ioi ε := Ioc_union_Ioi_eq_Ioi hOrder
  have hI : IntegrableOn F (Ioi ε) volume := by rw [←hUnion];exact hNearI.union hFarI
  refine ⟨hI,?_⟩
  rw [←hUnion,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hNearI hFarI]
  have hLogSq : (Real.log ε)^2=|Real.log ε|^2 := (sq_abs _).symm
  rw [hLogSq] at hFarB
  have hAbs : |Real.log ε|= -Real.log ε := abs_of_nonpos hLogε
  nlinarith only [hNearB,hFarB,hAbs,abs_nonneg (Real.log ε),sq_nonneg (|Real.log ε|)]

end
end AggarwalHuang
