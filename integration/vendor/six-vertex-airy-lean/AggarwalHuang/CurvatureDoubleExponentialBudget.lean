import AggarwalHuang.CurvatureIterationAspectBounds

/-!
# Double-exponential boundary errors
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_doubleExponential_decay {a b p q C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hC : 0 < C) :
    ∀ᶠ s : ℝ in atTop, C*Real.exp (-a*Real.exp (b*s^p)) ≤ Real.exp (-q*s) := by
  have hU : Tendsto (fun s : ℝ => s^p) atTop atTop := tendsto_rpow_atTop hp
  have hSmall := (isLittleO_rpow_exp_pos_mul_atTop (1/p) hb).bound (show 0 < a/(2*q) by positivity)
  filter_upwards [hU.eventually hSmall,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (Real.log C/q)] with s hBound hs hLog
  have hRoot : (s^p)^(1/p) = s := by
    rw [← Real.rpow_mul hs.le]
    field_simp [hp.ne']
    exact Real.rpow_one s
  have hBound' : s ≤ a/(2*q)*Real.exp (b*s^p) := by
    simpa only [hRoot,Real.norm_of_nonneg hs.le,Real.norm_of_nonneg (Real.exp_pos _).le] using hBound
  have hExp : 2*q*s ≤ a*Real.exp (b*s^p) := by
    have h := mul_le_mul_of_nonneg_left hBound' (show 0 ≤ 2*q by positivity)
    have hCancel : (2*q)*(a/(2*q)) = a := mul_div_cancel₀ a (mul_ne_zero (by norm_num) hq.ne')
    rw [← mul_assoc,hCancel] at h
    exact h
  have hLog' : Real.log C ≤ q*s := by
    simpa only [mul_comm] using (div_le_iff₀ hq).mp hLog
  rw [← Real.exp_log hC,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hExp,hLog']

theorem curvatureIterationAspect_lower_of_half_index {δ₀ s : ℝ}
    (hδ : 0 < δ₀) (hδSmall : δ₀ ≤ 1/4) (hs : 0 ≤ s) {k : ℕ}
    (hk : s^(1/3:ℝ) ≤ 2*((k:ℝ)+1)) :
    Real.exp ((1/2:ℝ)*s^(1/6:ℝ)) ≤ curvatureIterationAspect δ₀ k := by
  have hLog4 : 1 ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<4)).mpr
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hLogδ : 1 ≤ -Real.log δ₀ := by
    have h := Real.log_le_log hδ hδSmall
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (4:ℝ)≠0),Real.log_one,zero_sub] at h
    linarith only [h,hLog4]
  have hPow : (s^(1/6:ℝ))^2 = s^(1/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hs]
    norm_num
  have hRoot : (1/2:ℝ)*s^(1/6:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hk,hPow,Nat.cast_nonneg (α := ℝ) k]
  rw [curvatureIterationAspect,Real.rpow_def_of_pos hδ]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hLogδ (Real.sqrt_nonneg ((k:ℝ)+1))
  nlinarith only [h,hRoot]

end

end AggarwalHuang
