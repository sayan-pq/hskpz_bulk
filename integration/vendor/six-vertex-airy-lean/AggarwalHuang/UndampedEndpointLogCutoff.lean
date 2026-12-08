import AggarwalHuang.DysonNearFarLogarithmicBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Shifted endpoint logarithms on the far and tiny phase intervals -/
namespace AggarwalHuang
noncomputable section

theorem abs_log_sub_far_phase_le {ε c r : ℝ} (hε : 0 < ε) (hεOne : ε ≤ 1) (hc : c ≤ 2*ε)
    (hc0 : 0 ≤ c) (hr : 100*ε ≤ r) :
    r ≠ c ∧ |Real.log (|r-c|)| ≤ -Real.log ε+r := by
  have hGap : ε ≤ r-c := by linarith only [hc,hr,hε]
  have hGap0 : 0 < r-c := hε.trans_le hGap
  have hLower := Real.log_le_log hε hGap
  have hUpper := Real.log_le_self hGap0.le
  rw [abs_of_pos hGap0]
  refine ⟨ne_of_gt (sub_pos.mp hGap0),abs_le.mpr ⟨?_,?_⟩⟩
  · have hεLog : Real.log ε ≤ ε := Real.log_le_self hε.le
    linarith only [hLower,hr,hε]
  · have hLog := Real.log_nonpos hε.le hεOne
    linarith only [hUpper,hc0,hLog]

theorem abs_log_sub_tiny_phase_le {ε c r : ℝ} (hε : 0 < ε)
    (hc : ε/2 ≤ c) (hcOne : c ≤ 1) (hr : 0 ≤ r) (hrTiny : r ≤ ε/10000) :
    r ≠ c ∧ |Real.log (|r-c|)| ≤ -Real.log ε+Real.log 3 := by
  have hGap : ε/3 ≤ c-r := by linarith only [hc,hrTiny,hε]
  have hGap0 : 0 < c-r := (by positivity : 0 < ε/3).trans_le hGap
  have hUpper : c-r ≤ 1 := by linarith only [hcOne,hr]
  have hLog := Real.log_le_log (by positivity : 0 < ε/3) hGap
  rw [Real.log_div hε.ne' (by norm_num)] at hLog
  rw [abs_of_neg (by linarith only [hGap0] : r-c < 0)]
  have hEq : -(r-c)=c-r := by ring
  rw [hEq,abs_of_nonpos (Real.log_nonpos hGap0.le hUpper)]
  exact ⟨ne_of_lt (by linarith only [hGap0]),by linarith only [hLog]⟩

theorem dyson_phase_cutoff_log_constants {P : ℝ} (hP : 2 ≤ P) :
    -Real.log ((P^2)⁻¹)+Real.log 3 ≤ dysonNearFarLogConstant P := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hL := Real.log_nonneg hP1
  have h768 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 768)
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h3 : Real.log 3 ≤ 3 := Real.log_le_self (by norm_num)
  rw [Real.log_inv,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  unfold dysonNearFarLogConstant
  linarith only [hL,h768,h2,h3]

end
end AggarwalHuang
