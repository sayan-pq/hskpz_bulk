import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A uniform angular logarithmic integral

The cosine denominator is represented by a quadratic polynomial on the
unit circle. Factoring this polynomial and using the linear circle-log
formula gives a uniform lower bound for its logarithmic average.
-/

namespace AggarwalHuang

open Set MeasureTheory Polynomial Real Complex
open scoped Interval ComplexConjugate

noncomputable section

/-- The logarithmic cosine integrand is integrable on every finite
interval, including parameter values with zeros of the denominator. -/
theorem intervalIntegrable_log_div_abs_sub_mul_cos (r c a b : ℝ) :
    IntervalIntegrable (fun θ => Real.log (8/|c-r*Real.cos θ|)) volume a b := by
  have hAnalytic : AnalyticOnNhd ℝ (fun θ : ℝ => c-r*Real.cos θ) univ :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul Real.analyticOnNhd_cos)
  have hMer : MeromorphicOn (fun θ : ℝ => (8:ℝ)/(c-r*Real.cos θ)) univ :=
    analyticOnNhd_const.meromorphicOn.div hAnalytic.meromorphicOn
  have hI := (hMer.mono_set (subset_univ (uIcc a b))).intervalIntegrable_log
  convert hI using 1
  funext θ
  rw [Function.comp_apply,← Real.log_abs ((8:ℝ)/(c-r*Real.cos θ)),abs_div]
  norm_num

private def cosineQuadratic (r c : ℝ) : ℂ[X] :=
  C (r:ℂ)*X^2-C ((2*c:ℝ):ℂ)*X+C (r:ℂ)

private theorem cosineQuadratic_eval (r c : ℝ) (z : ℂ) :
    (cosineQuadratic r c).eval z=(r:ℂ)*z^2-2*(c:ℂ)*z+(r:ℂ) := by
  simp only [cosineQuadratic,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,Complex.ofReal_mul,
    Complex.ofReal_ofNat]

private theorem exists_cosineQuadratic_factorization {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    ∃ α β : ℂ,cosineQuadratic r c=C (r:ℂ)*(X-C α)*(X-C β) := by
  have hrC : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq ((c:ℂ)^2-(r:ℂ)^2) (by decide : 0 < (2:ℕ))
  let α := ((c:ℂ)+d)/(r:ℂ)
  let β := ((c:ℂ)-d)/(r:ℂ)
  have hSum : (r:ℂ)*(α+β)=2*(c:ℂ) := by
    dsimp only [α,β]
    field_simp
    ring
  have hNumerator : ((c:ℂ)+d)*((c:ℂ)-d)=(r:ℂ)^2 := by linear_combination -hd
  have hProduct : α*β=1 := by
    dsimp only [α,β]
    rw [div_mul_div_comm,hNumerator,← pow_two,div_self (pow_ne_zero 2 hrC)]
  refine ⟨α,β,Polynomial.funext fun z => ?_⟩
  rw [cosineQuadratic_eval]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  have hExpand : (r:ℂ)*(z-α)*(z-β)=
      (r:ℂ)*z^2-((r:ℂ)*(α+β))*z+(r:ℂ)*(α*β) := by ring
  rw [hSum,hProduct,mul_one] at hExpand
  exact hExpand.symm

private theorem log_le_circleAverage_cosineQuadratic {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Real.log r ≤ circleAverage (fun z => Real.log ‖(cosineQuadratic r c).eval z‖) 0 1 := by
  obtain ⟨α,β,hFactor⟩ := exists_cosineQuadratic_factorization hr.ne' c
  have hC : (C (r:ℂ) : ℂ[X]) ≠ 0 := by simpa using (Complex.ofReal_ne_zero.mpr hr.ne')
  have hFirst : (C (r:ℂ) : ℂ[X])*(X-C α) ≠ 0 := mul_ne_zero hC (X_sub_C_ne_zero α)
  have hBoth : (C (r:ℂ) : ℂ[X])*(X-C α)*(X-C β) ≠ 0 :=
    mul_ne_zero hFirst (X_sub_C_ne_zero β)
  have hLinear (a : ℂ) : (X-C a : ℂ[X]).logMahlerMeasure=Real.posLog ‖a‖ := by
    simp only [Polynomial.logMahlerMeasure_def,eval_sub,eval_X,eval_C,
      circleAverage_log_norm_sub_const_eq_posLog]
  change Real.log r ≤ (cosineQuadratic r c).logMahlerMeasure
  rw [hFactor,logMahlerMeasure_mul_eq_add_logMahlerMeasure hBoth,
    logMahlerMeasure_mul_eq_add_logMahlerMeasure hFirst,logMahlerMeasure_const,
    hLinear α,hLinear β,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  linarith only [Real.posLog_nonneg (x := ‖α‖),Real.posLog_nonneg (x := ‖β‖)]

private theorem norm_cosineQuadratic_circleMap (r c θ : ℝ) :
    ‖(cosineQuadratic r c).eval (circleMap 0 1 θ)‖=2*|c-r*Real.cos θ| := by
  let z := circleMap 0 1 θ
  have hNorm : ‖z‖=1 := by simp [z]
  have hConj : z*conj z=1 := by rw [Complex.mul_conj',hNorm]; norm_num
  have hRe : z.re=Real.cos θ := by simp [z,circleMap,Complex.exp_mul_I,Complex.cos_ofReal_re]
  have hEval : (cosineQuadratic r c).eval z=2*z*((r*z.re-c:ℝ):ℂ) := by
    rw [cosineQuadratic_eval]
    calc
      _ = (r:ℂ)*z*(z+conj z)-2*(c:ℂ)*z := by linear_combination -(r:ℂ)*hConj
      _ = _ := by rw [Complex.add_conj]; push_cast; ring
  change ‖(cosineQuadratic r c).eval z‖=_
  rw [hEval,norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,hNorm,mul_one,
    Complex.norm_real,Real.norm_eq_abs,hRe,abs_sub_comm]

private theorem circleAverage_eq_neg_pi_integral (p : ℂ[X]) :
    circleAverage (fun z => Real.log ‖p.eval z‖) 0 1=
      (2*Real.pi)⁻¹*(∫ θ in -Real.pi..Real.pi,Real.log ‖p.eval (circleMap 0 1 θ)‖) := by
  rw [circleAverage_eq_integral_add (-Real.pi),intervalIntegral.integral_comp_add_right
    (f := fun θ : ℝ => Real.log ‖p.eval (circleMap 0 1 θ)‖)]
  simp only [zero_add,smul_eq_mul,show 2*Real.pi+-Real.pi=Real.pi by ring]

/-- The raw angular integral has a universal bound for every real
offset as soon as the radius is at least one half. -/
theorem integral_log_div_abs_sub_mul_cos_le {r : ℝ} (hr : (1/2:ℝ) ≤ r) (c : ℝ) :
    (∫ θ in -Real.pi..Real.pi,Real.log (8/|c-r*Real.cos θ|)) ≤ 100 := by
  let p := cosineQuadratic r c
  let f (θ : ℝ) := Real.log ‖p.eval (circleMap 0 1 θ)‖
  have hrPos : 0 < r := (by norm_num : (0:ℝ) < 1/2).trans_le hr
  have hPeriodic : Function.Periodic f (2*Real.pi) := by
    intro θ
    exact congrArg (fun z : ℂ => Real.log ‖p.eval z‖) (periodic_circleMap 0 1 θ)
  have hPolyI : IntervalIntegrable f volume (-Real.pi) Real.pi :=
    hPeriodic.intervalIntegrable₀ Real.two_pi_pos.ne' p.intervalIntegrable_mahlerMeasure _ _
  have hRatio (θ : ℝ) : Real.log (8/|c-r*Real.cos θ|) ≤ Real.log 16-f θ := by
    dsimp only [f,p]
    rw [norm_cosineQuadratic_circleMap]
    by_cases hZero : |c-r*Real.cos θ|=0
    · rw [hZero,div_zero,Real.log_zero,mul_zero,Real.log_zero,sub_zero]
      exact Real.log_nonneg (by norm_num)
    · have hDiv : (8:ℝ)/|c-r*Real.cos θ|=16/(2*|c-r*Real.cos θ|) := by field_simp; norm_num
      rw [hDiv,Real.log_div (by norm_num) (mul_ne_zero (by norm_num) hZero)]
  have hAvg := log_le_circleAverage_cosineQuadratic hrPos c
  rw [circleAverage_eq_neg_pi_integral] at hAvg
  change Real.log r ≤ (2*Real.pi)⁻¹*(∫ θ in -Real.pi..Real.pi,f θ) at hAvg
  have hPolyLower : (2*Real.pi)*Real.log r ≤ ∫ θ in -Real.pi..Real.pi,f θ := by
    have h := mul_le_mul_of_nonneg_left hAvg Real.two_pi_pos.le
    simpa only [← mul_assoc,mul_inv_cancel₀ (ne_of_gt Real.two_pi_pos),one_mul] using h
  have hConst : IntervalIntegrable (fun _ : ℝ => Real.log 16) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hIntegral := intervalIntegral.integral_mono_on
    (show -Real.pi ≤ Real.pi by linarith only [Real.pi_pos])
    (intervalIntegrable_log_div_abs_sub_mul_cos r c (-Real.pi) Real.pi)
    (hConst.sub hPolyI) (fun θ _ => hRatio θ)
  rw [intervalIntegral.integral_sub hConst hPolyI,
    intervalIntegral.integral_const,smul_eq_mul] at hIntegral
  have hLogR := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hr
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at hLogR
  have hLogTwo : Real.log 2 ≤ (1:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    exact h
  have hLog16 : Real.log 16=4*Real.log 2 := by
    rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow]
    norm_num
  have hLogs : Real.log 16-Real.log r ≤ 5 := by linarith only [hLogR,hLogTwo,hLog16]
  have hScaled := mul_le_mul_of_nonneg_left hLogs Real.two_pi_pos.le
  nlinarith only [hIntegral,hPolyLower,hScaled,Real.pi_le_four]

/-- The same universal bound for the Lebesgue integral on the closed
angular interval used in the two-variable kernel estimates. -/
theorem setIntegral_log_div_abs_sub_mul_cos_le {r : ℝ} (hr : (1/2:ℝ) ≤ r) (c : ℝ) :
    (∫ θ in Icc (-Real.pi) Real.pi,Real.log (8/|c-r*Real.cos θ|)) ≤ 100 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (show -Real.pi ≤ Real.pi by linarith only [Real.pi_pos])]
  exact integral_log_div_abs_sub_mul_cos_le hr c

theorem integrableOn_log_div_abs_sub_mul_cos (r c : ℝ) :
    IntegrableOn (fun θ => Real.log (8/|c-r*Real.cos θ|)) (Icc (-Real.pi) Real.pi) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le
    (show -Real.pi ≤ Real.pi by linarith only [Real.pi_pos])).mp
      (intervalIntegrable_log_div_abs_sub_mul_cos r c (-Real.pi) Real.pi)

end
end AggarwalHuang
