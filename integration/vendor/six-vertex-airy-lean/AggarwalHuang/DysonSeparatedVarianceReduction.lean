import AggarwalHuang.DysonPolynomialWegnerBound
import AggarwalHuang.FiniteCountVarianceWindowComparison

/-! # Removing a narrow threshold window from the actual count variance -/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem dysonCountVariance_le_separated_covariance_add_window {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (x : closedChamber n) {b s a : ℝ} (hbs : b ≤ s) (hsa : s ≤ a) :
    variance (fun y => (gueCountAbove s y:ℝ)) (dysonMotionMeasure t x) ≤
      2*|covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
        (dysonMotionMeasure t x)|+
      6*(n:ℝ)^2*(a-b)*Real.sqrt (n:ℝ)*(Real.sqrt t)⁻¹ := by
  haveI : IsProbabilityMeasure (dysonMotionMeasure t x) := dysonMotionMeasure_isProbability ht x
  have h := variance_gueCountAbove_le_separated_covariance_add_card_window_mean
    (dysonMotionMeasure t x) hbs hsa
  refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (integral_dysonCountIn_Ioc_le hn ht x (hbs.trans hsa)) (by positivity : 0 ≤ 6*(n:ℝ))) _ |>.trans_eq ?_)
  ring

theorem dysonCountVariance_le_separated_covariance_add_one {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (x : closedChamber n) {b s a : ℝ} (hbs : b ≤ s) (hsa : s ≤ a)
    (hWidth : a-b ≤ Real.sqrt t/(6*(n:ℝ)^2*Real.sqrt (n:ℝ))) :
    variance (fun y => (gueCountAbove s y:ℝ)) (dysonMotionMeasure t x) ≤
      2*|covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
        (dysonMotionMeasure t x)|+1 := by
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hS : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hSN : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hN
  have hD : 0 < 6*(n:ℝ)^2*Real.sqrt (n:ℝ) := by positivity
  have hW := (le_div_iff₀ hD).mp hWidth
  have hW' : 6*(n:ℝ)^2*(a-b)*Real.sqrt (n:ℝ) ≤ Real.sqrt t := by nlinarith only [hW]
  have hW'' : 6*(n:ℝ)^2*(a-b)*Real.sqrt (n:ℝ)*(Real.sqrt t)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hS).mpr hW'
  exact (dysonCountVariance_le_separated_covariance_add_window hn ht x hbs hsa).trans
    (add_le_add_right hW'' _)

end
end AggarwalHuang
