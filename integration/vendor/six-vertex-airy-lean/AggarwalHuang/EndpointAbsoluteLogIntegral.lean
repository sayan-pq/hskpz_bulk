import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The absolute logarithm at an interval endpoint has an explicit finite mass -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem integral_abs_log_zero_to_le {a : ℝ} (ha : 0 < a) :
    (∫ x in (0:ℝ)..a,|Real.log x|) ≤ a*(|Real.log a|+1) := by
  have hLog : IntervalIntegrable Real.log volume 0 a := intervalIntegral.intervalIntegrable_log'
  have hBound (x : ℝ) (hx : x ∈ Ioo (0:ℝ) a) :
      |Real.log x| ≤ |Real.log a|+Real.log a-Real.log x := by
    have hMono := Real.log_le_log hx.1 hx.2.le
    have h := abs_sub_le (Real.log x) (Real.log a) 0
    simp only [sub_zero,abs_of_nonpos (sub_nonpos.mpr hMono)] at h
    linarith only [h]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ha.le hLog.abs
    ((intervalIntegrable_const (c := |Real.log a|+Real.log a)).sub hLog) hBound
  rw [intervalIntegral.integral_sub intervalIntegrable_const hLog,
    intervalIntegral.integral_const,integral_log] at h
  simp only [sub_zero,smul_eq_mul,Real.log_zero,zero_mul,sub_zero,add_zero] at h
  nlinarith only [h]

theorem intervalIntegrable_abs_log_add {r : ℝ} :
    IntervalIntegrable (fun p : ℝ => |Real.log (p+r)|) volume (-r) r := by
  simpa only [zero_sub,show 2*r-r=r by ring] using
    (intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := 2*r)).abs.comp_add_right r

theorem integral_abs_log_add_le {r : ℝ} (hr : 0 < r) :
    (∫ p in (-r)..r,|Real.log (p+r)|) ≤ 2*r*(|Real.log (2*r)|+1) := by
  have hEq := intervalIntegral.integral_comp_add_right (a := -r) (b := r) (fun x : ℝ => |Real.log x|) r
  rw [neg_add_cancel,show r+r=2*r by ring] at hEq
  rw [hEq]
  exact integral_abs_log_zero_to_le (by positivity)

end
end AggarwalHuang
