import AggarwalHuang.ExponentialLineMajorant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # A uniform exponential moment for a shifted logarithmic singularity -/
namespace AggarwalHuang
open Set MeasureTheory intervalIntegral
noncomputable section
set_option maxHeartbeats 1100000

def exponentialShiftedLogKernel (a q : ℝ) : ℝ := Real.exp (-q)*|Real.log (|q-a|)|

theorem measurable_exponentialShiftedLogKernel (a : ℝ) :
    Measurable (exponentialShiftedLogKernel a) := by
  unfold exponentialShiftedLogKernel
  fun_prop

theorem exponentialShiftedLogKernel_integrable_integral_le_six {a : ℝ}
    (ha : 0 ≤ a) (haOne : a ≤ 1) :
    Integrable (exponentialShiftedLogKernel a) positiveExponentialMeasure ∧
      (∫ q,exponentialShiftedLogKernel a q ∂positiveExponentialMeasure) ≤ 6 := by
  let K := exponentialShiftedLogKernel a
  let g : ℝ → ℝ := fun q => Real.exp (-q)*|Real.log q|
  have hK : Measurable K := measurable_exponentialShiftedLogKernel a
  have hLogInt : IntervalIntegrable (fun q : ℝ => Real.log (a-q)) volume 0 a := by
    have h := (intervalIntegrable_log' (a:=0) (b:=a)).comp_sub_left a
    simpa only [sub_zero,sub_self] using h.symm
  have hLogI : IntegrableOn (fun q : ℝ => -Real.log (a-q)) (Ioc 0 a) := hLogInt.neg.1
  have hCompare (q : ℝ) (hq : q ∈ Ioc 0 a) : K q ≤ -Real.log (a-q) := by
    have hArg : 0 ≤ a-q := sub_nonneg.mpr hq.2
    have hArgOne : a-q ≤ 1 := by linarith only [hq.1,haOne]
    have hLog := Real.log_nonpos hArg hArgOne
    have hExp : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hq.1])
    dsimp only [K,exponentialShiftedLogKernel]
    rw [abs_of_nonpos (sub_nonpos.mpr hq.2),neg_sub,abs_of_nonpos hLog]
    exact mul_le_of_le_one_left (neg_nonneg.mpr hLog) hExp
  have hLeftI : IntegrableOn K (Ioc 0 a) := hLogI.mono' hK.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun q hq => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [K,exponentialShiftedLogKernel];positivity)]
      exact hCompare q hq)
  have hLeftEq : (∫ q in Ioc 0 a,-Real.log (a-q))=a-a*Real.log a := by
    rw [←intervalIntegral.integral_of_le ha,intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,integral_log_from_zero]
    ring
  have hScalar : a-a*Real.log a ≤ 1 := by
    by_cases h : a=0
    · simp only [h,zero_mul,sub_self];norm_num
    · have hPos : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
      have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hPos) ha
      rw [mul_sub,mul_one,mul_inv_cancel₀ hPos.ne'] at h
      linarith only [h]
  have hLeftB : (∫ q in Ioc 0 a,K q) ≤ 1 := by
    have h := integral_mono_ae hLeftI hLogI ((ae_restrict_mem measurableSet_Ioc).mono hCompare)
    rw [hLeftEq] at h
    exact h.trans hScalar
  have hImage : (fun q : ℝ => q-a) '' Ioi a=Ioi 0 := by
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩;exact sub_pos.mpr (show a < r from hr)
    · intro hq; change 0 < q at hq; refine ⟨q+a,by change a < q+a;linarith only [hq],?_⟩;ring
  have hD (q : ℝ) (hq : q ∈ Ioi a) : HasDerivWithinAt (fun q : ℝ => q-a) 1 (Ioi a) q :=
    ((hasDerivAt_id q).sub_const a).hasDerivWithinAt
  have hInj : InjOn (fun q : ℝ => q-a) (Ioi a) := by
    intro q hq r hr he;linarith only [he]
  have hShiftI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD hInj g)
  rw [hImage] at hShiftI
  have hGI : IntegrableOn g (Ioi 0) := integrable_positive_exp_abs_log
  have hShifted : IntegrableOn (fun q => g (q-a)) (Ioi a) := by
    simpa only [abs_one,one_smul] using hShiftI.mp hGI
  have hShiftEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hD hInj g
  rw [hImage] at hShiftEq
  simp only [abs_one,one_smul] at hShiftEq
  have hRightPoint (q : ℝ) (hq : q ∈ Ioi a) : K q=Real.exp (-a)*g (q-a) := by
    have hArg : 0 < q-a := sub_pos.mpr hq
    dsimp only [K,g,exponentialShiftedLogKernel]
    rw [abs_of_pos hArg,show -q= -a+(-(q-a)) by ring,Real.exp_add,mul_assoc]
  have hRightI : IntegrableOn K (Ioi a) := (hShifted.const_mul (Real.exp (-a))).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => (hRightPoint q hq).symm)
  have hRightEq : (∫ q in Ioi a,K q)=Real.exp (-a)*(∫ q in Ioi 0,g q) := by
    rw [hShiftEq,←MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi hRightPoint
  have hRightB : (∫ q in Ioi a,K q) ≤ 5 := by
    rw [hRightEq]
    have hExp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have hGB : (∫ q in Ioi 0,g q) ≤ 5 := integral_positive_exp_abs_log_le_five
    have hGN : 0 ≤ (∫ q in Ioi 0,g q) := integral_nonneg (fun q => by dsimp only [g];positivity)
    exact (mul_le_of_le_one_left hGN hExp).trans hGB
  have hDisj : Disjoint (Ioc 0 a) (Ioi a) := Ioc_disjoint_Ioi le_rfl
  have hUnion : Ioc 0 a ∪ Ioi a=Ioi 0 := Ioc_union_Ioi_eq_Ioi ha
  have hInt : IntegrableOn K (Ioi 0) := by rw [←hUnion];exact hLeftI.union hRightI
  refine ⟨hInt,?_⟩
  change (∫ q in Ioi 0,K q) ≤ 6
  rw [←hUnion,setIntegral_union hDisj measurableSet_Ioi hLeftI hRightI]
  linarith only [hLeftB,hRightB]

end
end AggarwalHuang
