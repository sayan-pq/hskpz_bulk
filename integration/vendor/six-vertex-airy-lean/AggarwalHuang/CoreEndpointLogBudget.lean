import AggarwalHuang.ReflectedEndpointComplexLogBound
import AggarwalHuang.EndpointAbsoluteLogIntegral

/-! # Finite logarithmic budgets from the actual endpoint distance scales -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem abs_log_norm_le_endpoint_distance_budget {δ r : ℝ} {z : ℂ}
    (hδ : 0 < δ) (_hr : 0 < r) (hLo : δ/4 ≤ ‖z‖) (hHi : ‖z‖ ≤ 4*r) :
    |Real.log ‖z‖| ≤ |Real.log δ|+Real.log 4+|Real.log (4*r)| := by
  have hZ : 0 < ‖z‖ := (div_pos hδ (by norm_num)).trans_le hLo
  have hLower := Real.log_le_log (div_pos hδ (by norm_num)) hLo
  rw [Real.log_div hδ.ne' (by norm_num : (4:ℝ) ≠ 0)] at hLower
  have hUpper := Real.log_le_log hZ hHi
  have h4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  apply abs_le.mpr
  constructor
  · linarith only [hLower,neg_abs_le (Real.log δ),abs_nonneg (Real.log (4*r))]
  · linarith only [hUpper,le_abs_self (Real.log (4*r)),abs_nonneg (Real.log δ),h4]

theorem abs_log_norm_le_height_distance_budget {v : ℝ} {z : ℂ}
    (hv : 0 < v) (hLo : v ≤ ‖z‖) (hHi : ‖z‖ ≤ 3*v) :
    |Real.log ‖z‖| ≤ |Real.log v|+Real.log 3 := by
  have hZ : 0 < ‖z‖ := hv.trans_le hLo
  have hLower := Real.log_le_log hv hLo
  have hUpper := Real.log_le_log hZ hHi
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hv.ne'] at hUpper
  have h3 : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  apply abs_le.mpr
  constructor
  · linarith only [hLower,neg_abs_le (Real.log v),h3]
  · linarith only [hUpper,le_abs_self (Real.log v)]

theorem intervalIntegrable_abs_log_core_endpoint {r : ℝ} (left : Bool) :
    IntervalIntegrable (fun p : ℝ => |Real.log (|p-(if left then -r else r)|)|) volume (-r) r := by
  cases left
  · have h := (intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := 2*r)).abs.comp_sub_left r
    have hEq : (fun p : ℝ => |Real.log (|p-r|)|)=(fun p => |Real.log (r-p)|) := by
      funext p
      rw [Real.log_abs,show p-r= -(r-p) by ring,Real.log_neg_eq_log]
    change IntervalIntegrable (fun p : ℝ => |Real.log (|p-r|)|) volume (-r) r
    rw [hEq]
    simpa only [show r-2*r= -r by ring,sub_zero] using h.symm
  · simpa only [if_true,sub_neg_eq_add,Real.log_abs] using (intervalIntegrable_abs_log_add (r := r))

theorem integral_abs_log_core_endpoint_le {r : ℝ} (hr : 0 < r) (left : Bool) :
    (∫ p in (-r)..r,|Real.log (|p-(if left then -r else r)|)|) ≤ 2*r*(|Real.log (2*r)|+1) := by
  cases left
  · have hEq : (fun p : ℝ => |Real.log (|p-r|)|)=(fun p => |Real.log (r-p)|) := by
      funext p
      rw [Real.log_abs,show p-r= -(r-p) by ring,Real.log_neg_eq_log]
    change (∫ p in (-r)..r,|Real.log (|p-r|)|) ≤ _
    rw [hEq]
    have hInt : (∫ p in (-r)..r,|Real.log (r-p)|)=(∫ p in (0:ℝ)..(2*r),|Real.log p|) := by
      simpa only [sub_self,show r-(-r)=2*r by ring] using
        (intervalIntegral.integral_comp_sub_left (a := -r) (b := r) (fun x : ℝ => |Real.log x|) r)
    rw [hInt]
    exact integral_abs_log_zero_to_le (by positivity)
  · simpa only [if_true,sub_neg_eq_add,Real.log_abs] using integral_abs_log_add_le hr

end
end AggarwalHuang
