import AggarwalHuang.CurvatureIterationStopping

/-!
# A lower bound on the number of curvature scales
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_realPower_separation {p q C : ℝ} (hpq : p < q) (hC : 0 < C) :
    ∀ᶠ s : ℝ in atTop, s^p ≤ C*s^q := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually_ge_atTop C⁻¹,
    eventually_gt_atTop (0:ℝ)] with s hs hs₀
  have hOne : 1 ≤ C*s^(q-p) := by
    simpa only [mul_inv_cancel₀ hC.ne'] using mul_le_mul_of_nonneg_left hs hC.le
  calc
    s^p = 1*s^p := by ring
    _ ≤ (C*s^(q-p))*s^p := mul_le_mul_of_nonneg_right hOne (Real.rpow_nonneg hs₀.le _)
    _ = C*s^q := by rw [mul_assoc,← Real.rpow_add hs₀]; congr 1; ring

theorem eventually_curvatureIteration_width_log_budget :
    ∀ᶠ s : ℝ in atTop, 3*Real.log 4*s^(1/3:ℝ)+2*s^(1/6:ℝ)*Real.log s+Real.log 3 ≤
      Real.sqrt s := by
  have hLog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hPower := eventually_realPower_separation (p := (1/3:ℝ)) (q := (1/2:ℝ))
    (C := (12*Real.log 4)⁻¹) (by norm_num) (inv_pos.mpr (by positivity))
  have hLog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).bound (by norm_num : (0:ℝ)<1/8)
  filter_upwards [hPower,hLog,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop (2*Real.log 3)]
    with s hPower hLog hs hRoot
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hLog' : Real.log s ≤ (1/8:ℝ)*s^(1/3:ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hs),
      Real.norm_of_nonneg (Real.rpow_nonneg hs₀.le _)] using hLog
  have hFirst : 3*Real.log 4*s^(1/3:ℝ) ≤ (1/4:ℝ)*s^(1/2:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hPower (show 0 ≤ 3*Real.log 4 by positivity)
    convert h using 1
    field_simp [hLog4.ne']
    ring
  have hSecond : 2*s^(1/6:ℝ)*Real.log s ≤ (1/4:ℝ)*s^(1/2:ℝ) := by
    calc
      _ ≤ 2*s^(1/6:ℝ)*((1/8:ℝ)*s^(1/3:ℝ)) :=
        mul_le_mul_of_nonneg_left hLog' (by positivity)
      _ = _ := by rw [show (1/2:ℝ)=1/6+1/3 by norm_num,Real.rpow_add hs₀]; ring
  rw [Real.sqrt_eq_rpow]
  linarith only [hFirst,hSecond,hRoot]

theorem eventually_curvatureIteration_width_lower :
    ∀ᶠ n : ℕ in atTop, ∀ {δ₀ : ℝ}, (Real.log (n:ℝ))⁻¹ ≤ δ₀ → δ₀ ≤ 1 →
      ∀ k : ℕ, (k:ℝ) ≤ 2*(Real.log (n:ℝ))^(1/3:ℝ) →
        3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually eventually_curvatureIteration_width_log_budget,
    hLog.eventually_ge_atTop 1] with n hn hLog₁
  let s := Real.log (n:ℝ)
  have hs : 0 < s := zero_lt_one.trans_le hLog₁
  have hLogS : 0 ≤ Real.log s := Real.log_nonneg hLog₁
  have hP : 1 ≤ s^(1/3:ℝ) := Real.one_le_rpow hLog₁ (by norm_num)
  intro δ₀ hδLow hδHigh k hk
  have hδ : 0 < δ₀ := (inv_pos.mpr hs).trans_le hδLow
  have hLogδ : -Real.log δ₀ ≤ Real.log s := by
    have h := Real.log_le_log (inv_pos.mpr hs) hδLow
    rw [Real.log_inv] at h
    linarith only [h]
  have hLogδ₀ : 0 ≤ -Real.log δ₀ := neg_nonneg.mpr (Real.log_nonpos hδ.le hδHigh)
  have hK : (k:ℝ)+1 ≤ 3*s^(1/3:ℝ) := by linarith only [hk,hP]
  have hRootPow : (s^(1/6:ℝ))^2 = s^(1/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hs.le]
    norm_num
  have hRoot : Real.sqrt ((k:ℝ)+1) ≤ 2*s^(1/6:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hK,hRootPow,Real.rpow_nonneg hs.le (1/3:ℝ)]
  have hAspect := mul_le_mul hRoot hLogδ hLogδ₀ (by positivity : 0 ≤ 2*s^(1/6:ℝ))
  have hHeight := mul_le_mul_of_nonneg_right hK (Real.log_pos (by norm_num : (1:ℝ)<4)).le
  have hAspectPos : 0 < curvatureIterationAspect δ₀ k := Real.rpow_pos_of_pos hδ _
  have hWlog : Real.log 3-Real.sqrt s ≤ Real.log (curvatureIterationWidth δ₀ k) := by
    rw [curvatureIterationWidth,Real.log_div (curvatureIterationHeight_pos k).ne'
      hAspectPos.ne',log_curvatureIterationHeight,
      curvatureIterationAspect,Real.log_rpow hδ]
    change 3*Real.log 4*s^(1/3:ℝ)+2*s^(1/6:ℝ)*Real.log s+Real.log 3 ≤ Real.sqrt s at hn
    nlinarith only [hAspect,hHeight,hn]
  calc
    3*curvatureMeshScale n = Real.exp (Real.log 3-Real.sqrt s) := by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<3)]
      simp only [curvatureMeshScale,s,Real.exp_neg,div_eq_mul_inv]
    _ ≤ Real.exp (Real.log (curvatureIterationWidth δ₀ k)) := Real.exp_le_exp.mpr hWlog
    _ = _ := Real.exp_log (curvatureIterationWidth_pos hδ k)

theorem eventually_curvatureIterationLast_lower :
    ∀ᶠ n : ℕ in atTop, ∀ {δ₀ : ℝ}, (Real.log (n:ℝ))⁻¹ ≤ δ₀ → δ₀ ≤ 1 →
      (Real.log (n:ℝ))^(1/3:ℝ) ≤ (curvatureIterationLast δ₀ n:ℝ) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_curvatureIteration_width_lower,hLog.eventually_ge_atTop 1]
    with n hn hLog₁
  intro δ₀ hLow hHigh
  let k := ⌈(Real.log (n:ℝ))^(1/3:ℝ)⌉₊
  have hs : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hLog₁
  have hP : 1 ≤ (Real.log (n:ℝ))^(1/3:ℝ) := Real.one_le_rpow hLog₁ (by norm_num)
  have hk : (k:ℝ) ≤ 2*(Real.log (n:ℝ))^(1/3:ℝ) := by
    have h := (Nat.ceil_lt_add_one (Real.rpow_nonneg hs.le (1/3:ℝ))).le
    change (k:ℝ) ≤ (Real.log (n:ℝ))^(1/3:ℝ)+1 at h
    linarith only [h,hP]
  have hLe := curvatureIteration_le_last ((inv_pos.mpr hs).trans_le hLow) hHigh (hn hLow hHigh k hk)
  exact (Nat.le_ceil _).trans (by exact_mod_cast hLe)

end

end AggarwalHuang
