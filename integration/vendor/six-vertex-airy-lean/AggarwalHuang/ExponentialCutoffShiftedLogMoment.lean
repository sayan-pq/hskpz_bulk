import AggarwalHuang.ExponentialShiftedLogIntegral
import AggarwalHuang.ExponentialCutoffLogMoment
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Shifted logarithms preserve logarithmic cutoff pole moments -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem integrableOn_abs_log_sub_Ioc {a : ℝ} (_ha : 0 ≤ a) :
    IntegrableOn (fun q : ℝ => |Real.log (|q-a|)|) (Ioc 0 (2*a)) volume := by
  have h := (intervalIntegral.intervalIntegrable_log' (a:= -a) (b:=a)).abs.comp_sub_right a
  have h' : IntervalIntegrable (fun q : ℝ => |Real.log (|q-a|)|) volume 0 (2*a) := by
    simpa only [Real.log_abs,neg_add_cancel,show a+a=2*a by ring] using h
  exact h'.1

private theorem unit_shift_log_compact_integral_le :
    (∫ q in Ioc (0:ℝ) 2,|Real.log (|q-1|)|) ≤ 54 := by
  let L : ℝ → ℝ := fun q => |Real.log (|q-1|)|
  have hL : IntegrableOn L (Ioc 0 2) volume := by simpa only [mul_one] using integrableOn_abs_log_sub_Ioc (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨hK,hKB⟩ := exponentialShiftedLogKernel_integrable_integral_le_six (by norm_num : (0:ℝ) ≤ 1) le_rfl
  have hK0 : IntegrableOn (exponentialShiftedLogKernel 1) (Ioi 0) volume := hK
  have hKC : IntegrableOn (exponentialShiftedLogKernel 1) (Ioc 0 2) volume :=
    hK0.mono_set Ioc_subset_Ioi_self
  have hPoint (q : ℝ) (hq : q ∈ Ioc (0:ℝ) 2) : L q ≤ Real.exp 2*exponentialShiftedLogKernel 1 q := by
    have hExp : 1 ≤ Real.exp (2-q) := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hq.2)
    have h := mul_le_mul_of_nonneg_right hExp (abs_nonneg (Real.log |q-1|))
    dsimp only [L,exponentialShiftedLogKernel]
    rw [one_mul,show 2-q=2+(-q) by ring,Real.exp_add] at h
    nlinarith only [h]
  have hComp := integral_mono_ae hL (hKC.const_mul (Real.exp 2)) ((ae_restrict_mem measurableSet_Ioc).mono hPoint)
  rw [integral_const_mul] at hComp
  have hKCbound : (∫ q in Ioc (0:ℝ) 2,exponentialShiftedLogKernel 1 q) ≤ 6 :=
    (setIntegral_mono_set hK0 (ae_of_all _ fun q => by unfold exponentialShiftedLogKernel;positivity)
      (show Ioc (0 : ℝ) 2 ≤ᵐ[volume] Ioi 0 from ae_of_all _ fun q hq => hq.1)).trans hKB
  have hExpOne : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have hExpTwo : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [hExpOne,Real.exp_nonneg (1:ℝ)]
  exact hComp.trans ((mul_le_mul_of_nonneg_left hKCbound (Real.exp_nonneg _)).trans
    (by nlinarith only [hExpTwo]))

theorem integral_abs_log_sub_Ioc_le_scaled {a : ℝ} (ha : 0 < a) :
    (∫ q in Ioc 0 (2*a),|Real.log (|q-a|)|) ≤ a*(2*|Real.log a|+54) := by
  let L : ℝ → ℝ := fun q => |Real.log (|q-a|)|
  let L₁ : ℝ → ℝ := fun q => |Real.log (|q-1|)|
  have hImage : (fun q : ℝ => a*q) '' Ioc 0 2=Ioc 0 (2*a) := by
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨mul_pos ha hr.1,by nlinarith only [hr.2,ha]⟩
    · intro hq
      refine ⟨q/a,⟨div_pos hq.1 ha,(div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hq.2)⟩,?_⟩
      field_simp
  have hD (q : ℝ) (hq : q ∈ Ioc (0:ℝ) 2) : HasDerivWithinAt (fun q : ℝ => a*q) a (Ioc 0 2) q := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id q).const_mul a).hasDerivWithinAt (s:=Ioc (0:ℝ) 2)
  have hInj : InjOn (fun q : ℝ => a*q) (Ioc 0 2) := fun _ _ _ _ he => mul_left_cancel₀ ha.ne' he
  have hEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hD hInj L
  rw [hImage] at hEq
  simp only [abs_of_pos ha,smul_eq_mul] at hEq
  have hLI : IntegrableOn L (Ioc 0 (2*a)) volume := integrableOn_abs_log_sub_Ioc ha.le
  have hPullI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hD hInj L)
  rw [hImage] at hPullI
  have hPull : IntegrableOn (fun q => a*L (a*q)) (Ioc 0 2) volume := by
    simpa only [abs_of_pos ha,smul_eq_mul] using hPullI.mp hLI
  have hL₁ : IntegrableOn L₁ (Ioc 0 2) volume := by simpa only [mul_one] using integrableOn_abs_log_sub_Ioc (by norm_num : (0:ℝ) ≤ 1)
  have hConst : IntegrableOn (fun _ : ℝ => |Real.log a|) (Ioc 0 2) volume := integrableOn_const (by simp [Real.volume_Ioc])
  have hMajor := (hConst.add hL₁).const_mul a
  have hPoint (q : ℝ) : L (a*q) ≤ |Real.log a|+L₁ q := by
    by_cases hq : q=1
    · simp only [hq,L,L₁,mul_one,sub_self,abs_zero,Real.log_zero,add_zero]
      exact abs_nonneg _
    · have hArg : a*q-a=a*(q-1) := by ring
      dsimp only [L,L₁]
      rw [hArg,abs_mul,abs_of_pos ha,Real.log_mul ha.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hq))]
      exact abs_add_le _ _
  have h := integral_mono_ae hPull hMajor (ae_of_all _ fun q => mul_le_mul_of_nonneg_left (hPoint q) ha.le)
  simp only [Pi.add_apply] at h
  simp_rw [integral_const_mul] at h
  rw [integral_add hConst hL₁,setIntegral_const,
    Real.volume_real_Ioc_of_le (by norm_num : (0:ℝ) ≤ 2),sub_zero,smul_eq_mul] at h
  rw [hEq,integral_const_mul]
  exact h.trans (mul_le_mul_of_nonneg_left
    (by have hB := unit_shift_log_compact_integral_le; change (∫ q in Ioc (0:ℝ) 2,L₁ q) ≤ 54 at hB; linarith only [hB]) ha.le)

theorem exponentialCutoff_shiftedLog_integrable_integral_le {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hεa : ε ≤ a) (haScale : a ≤ 2000*ε) (haOne : a ≤ 1) :
    let F : ℝ → ℝ := fun q => exponentialCutoffPoleWeight q*|Real.log (|q-a|)|
    IntegrableOn F (Ioi ε) volume ∧
      (∫ q in Ioi ε,F q) ≤ 1000000*(1+|Real.log ε|)^2 := by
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
  have hNearB : (∫ q in Ioc ε (2*a),F q) ≤ 4000*(2*|Real.log ε|+54) := by
    have h := integral_mono_ae hNearI hNearMajor ((ae_restrict_mem measurableSet_Ioc).mono hNearPoint)
    rw [integral_const_mul] at h
    have hLNear := (setIntegral_mono_set hLI (ae_of_all _ fun q => abs_nonneg (Real.log |q-a|)) (show Ioc ε (2 * a) ≤ᵐ[volume] Ioc 0 (2 * a) from ae_of_all _ fun q hq => hNearSub hq)).trans hLB
    have h2 := mul_le_mul_of_nonneg_left hLNear (by positivity : 0 ≤ 2/ε)
    have hFactor : (2/ε)*a ≤ 4000 := by rw [div_mul_eq_mul_div];apply (div_le_iff₀ hε).mpr; nlinarith only [haScale]
    have hTerm : 0 ≤ 2*|Real.log a|+54 := by positivity
    have h3 := mul_le_mul_of_nonneg_right hFactor hTerm
    have h4 := mul_le_mul_of_nonneg_left (show 2*|Real.log a|+54 ≤ 2*|Real.log ε|+54 by linarith only [hLogCompare])
      (by norm_num : (0:ℝ) ≤ 4000)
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
    have hSubB := setIntegral_mono_set hMI ((ae_restrict_mem measurableSet_Ioi).mono hMNonneg) (show Ioi (2 * a) ≤ᵐ[volume] Ioi ε from ae_of_all _ fun q hq => hFarSub hq)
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
