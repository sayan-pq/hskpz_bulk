import AggarwalHuang.CurvatureIterationLowerTime

/-!
# Accumulated finite-size errors through all curvature scales
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_curvatureIterationNoise_budget :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ (Real.log (n:ℝ))^(3/4:ℝ) →
      (4:ℝ)^(k+2)*(n:ℝ)^(-(13/20:ℝ)) ≤ (Real.log (n:ℝ))^(-(1/2:ℝ))/8 := by
  have hLog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hPower := eventually_realPower_separation (p := (3/4:ℝ)) (q := 1)
    (C := 13/(80*Real.log 4)) (by norm_num) (by positivity)
  have hExp := (isLittleO_rpow_exp_pos_mul_atTop (1/2:ℝ)
    (by norm_num : (0:ℝ)<13/40)).bound (by norm_num : (0:ℝ)<1/8)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually hPower,hLog.eventually hExp,
    hLog.eventually_ge_atTop (160*Real.log 4/13),hLog.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hPower hExp hLarge hLog₀ hn
  let s := Real.log (n:ℝ)
  have hs : 0 < s := hLog₀
  have hPower' : s^(3/4:ℝ) ≤ 13/(80*Real.log 4)*s := by
    simpa only [s, Function.comp_def, Real.rpow_one] using! hPower
  have hFirst : Real.log 4*s^(3/4:ℝ) ≤ (13/80:ℝ)*s := by
    have h := mul_le_mul_of_nonneg_left hPower' hLog4.le
    convert h using 1
    field_simp [hLog4.ne']
  have hSecond : 2*Real.log 4 ≤ (13/80:ℝ)*s := by
    have h := (div_le_iff₀ (by norm_num : (0:ℝ)<13)).mp hLarge
    change 160*Real.log 4 ≤ s*13 at h
    linarith only [h]
  have hExp' : s^(1/2:ℝ) ≤ (1/8:ℝ)*Real.exp ((13/40:ℝ)*s) := by
    change ‖s^(1/2:ℝ)‖ ≤ (1/8:ℝ)*‖Real.exp ((13/40:ℝ)*s)‖ at hExp
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hs.le _),Real.norm_of_nonneg (Real.exp_pos _).le]
      using hExp
  have hExpInv : Real.exp (-(13/40:ℝ)*s) ≤ s^(-(1/2:ℝ))/8 := by
    have hB : 8*s^(1/2:ℝ) ≤ Real.exp ((13/40:ℝ)*s) := by linarith only [hExp']
    have h := inv_anti₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hs _)) hB
    rw [← Real.exp_neg,mul_inv,← Real.rpow_neg hs.le] at h
    convert h using 1 <;> ring
  intro k hk
  have hBound : ((k:ℝ)+2)*Real.log 4 ≤ (13/40:ℝ)*s := by
    have hK := mul_le_mul_of_nonneg_left hk hLog4.le
    nlinarith only [hK,hFirst,hSecond]
  refine le_trans ?_ hExpInv
  rw [← Real.exp_log (pow_pos (by norm_num : (0:ℝ)<4) (k+2)),Real.log_pow,
    Real.rpow_def_of_pos (by exact_mod_cast hn : 0 < (n:ℝ)),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  change ((k:ℝ)+2)*Real.log 4+s*(-(13/20:ℝ)) ≤ -(13/40:ℝ)*s
  linarith only [hBound]

end

end AggarwalHuang
