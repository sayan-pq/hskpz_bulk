import AggarwalHuang.ExponentialCutoffShiftedLogMoment

/-! # A compact shifted-log moment with polynomial growth in a large endpoint -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem large_shifted_log_compact_integrable_integral_le {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun r : ℝ => |Real.log (|r-c|)|) (Ioc 0 (2*c)) volume ∧
      (∫ r in Ioc 0 (2*c),|Real.log (|r-c|)|) ≤ 56*c^2 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hLog0 : 0 ≤ Real.log c := Real.log_nonneg hc
  have hLog := Real.log_le_sub_one_of_pos hc0
  have h := integral_abs_log_sub_Ioc_le_scaled hc0
  rw [abs_of_nonneg hLog0] at h
  have hScale := mul_le_mul_of_nonneg_left hLog hc0.le
  refine ⟨integrableOn_abs_log_sub_Ioc hc0.le,?_⟩
  nlinarith only [h,hScale,hc,sq_nonneg (c-1)]

end
end AggarwalHuang
