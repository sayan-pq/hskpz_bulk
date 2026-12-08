import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Every fixed polynomial factor is absorbed by the closing-strip Gaussian -/
namespace AggarwalHuang
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem tendsto_one_add_pow_mul_gaussian_atTop (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => (1+X)^p*Real.exp (-c*X^2)) atTop (𝓝 0) := by
  have hLimit := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) c hc).const_mul ((2:ℝ)^p)
  simp only [mul_zero,Real.rpow_natCast] at hLimit
  apply squeeze_zero' ?_ ?_ hLimit
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    exact mul_nonneg (pow_nonneg (by linarith only [hX] : 0 ≤ 1+X) p) (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    have hPow := pow_le_pow_left₀ (by linarith only [hX] : 0 ≤ 1+X)
      (show 1+X ≤ 2*X by linarith only [hX]) p
    have hExp : Real.exp (-c*X^2) ≤ Real.exp (-c*X) := Real.exp_le_exp.mpr (by
      have hSq : X ≤ X^2 := by nlinarith only [hX,sq_nonneg (X-1)]
      exact mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hc.le))
    have h := mul_le_mul hPow hExp (Real.exp_nonneg _) (pow_nonneg (by positivity : 0 ≤ 2*X) p)
    exact h.trans_eq (by rw [mul_pow];ring)

theorem tendsto_polynomial_gaussian_budget {α : Type*} {l : Filter α} (X : α → ℝ)
    (hX : Tendsto X l atTop) (C : ℝ) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q => C*(1+X q)^p*Real.exp (-c*(X q)^2)) l (𝓝 0) := by
  have h := ((tendsto_one_add_pow_mul_gaussian_atTop p hc).comp hX).const_mul C
  simpa only [Function.comp_apply,mul_zero,mul_assoc] using h

end
end AggarwalHuang
