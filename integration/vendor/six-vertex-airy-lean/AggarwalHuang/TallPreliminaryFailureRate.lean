import AggarwalHuang.TallDensityMeshBudgets

/-!
# Converting the rank-exponential error to the paper's log-square rate
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_rankExp_le_logSquare {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n →
      Real.exp (-(1/5)*(n:ℝ)) ≤ Real.exp (-ξ*(Real.log (k:ℝ))^2) := by
  have hLog := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).def
    (by norm_num : (0:ℝ)<1)
  have hLogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hLog
  have hRoot := ((tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (5*ξ)
  filter_upwards [hLogNat,hRoot,eventually_ge_atTop (1:ℕ)] with k hLog hRoot hk
  intro n hn
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hLogBound : (Real.log (k:ℝ))^2 ≤ Real.sqrt (k:ℝ) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hLog 2
    simp only [one_mul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hK _),sq_abs] at h
    rw [← Real.rpow_mul_natCast hK.le,show (1/4:ℝ)*(2:ℕ)=1/2 by norm_num,
      ← Real.sqrt_eq_rpow] at h
    exact h
  change 5*ξ ≤ (k:ℝ)^(1/2:ℝ) at hRoot
  rw [← Real.sqrt_eq_rpow] at hRoot
  have hSquare := Real.sq_sqrt hK.le
  have hProd := mul_le_mul_of_nonneg_right hRoot (Real.sqrt_nonneg (k:ℝ))
  have hCast : (k:ℝ) ≤ n := by exact_mod_cast hn
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hLogBound hξ.le,hSquare,hProd,hCast]

end
end AggarwalHuang
