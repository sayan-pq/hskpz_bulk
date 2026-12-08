import AggarwalHuang.CurvatureIterationLowerTime

/-!
# The final aspect-ratio bounds in Lemma 17.5
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem curvatureIterationAspect_upper_of_width {δ₀ : ℝ} (hδ : 0 < δ₀) {n k : ℕ}
    (hWidth : 3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k) :
    curvatureIterationAspect δ₀ k ≤ Real.exp (Real.sqrt (Real.log (n:ℝ))) := by
  have hA : 0 < curvatureIterationAspect δ₀ k := Real.rpow_pos_of_pos hδ _
  have hη := curvatureMeshScale_pos n
  have hH := (curvatureIterationHeight_le_quarter k).trans (by norm_num : (1/4:ℝ) ≤ 1)
  have hProduct : curvatureIterationAspect δ₀ k*curvatureMeshScale n ≤ 1 := by
    have hW := (le_div_iff₀ hA).mp hWidth
    have hP := mul_nonneg hA.le hη.le
    nlinarith only [hW,hH,hP]
  have hBound : curvatureIterationAspect δ₀ k ≤ (curvatureMeshScale n)⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hη).mpr hProduct
  simpa only [curvatureMeshScale,Real.exp_neg,inv_inv] using hBound

theorem curvatureIterationAspect_lower_of_index {δ₀ s : ℝ} (hδ : 0 < δ₀) (hδSmall : δ₀ ≤ 1/4)
    (hs : 0 ≤ s) {k : ℕ} (hk : s^(1/3:ℝ) ≤ (k:ℝ)) :
    Real.exp (s^(1/6:ℝ)) ≤ curvatureIterationAspect δ₀ k := by
  have hLog4 : 1 ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<4)).mpr
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hLogδ : 1 ≤ -Real.log δ₀ := by
    have h := Real.log_le_log hδ hδSmall
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (4:ℝ)≠0),Real.log_one,zero_sub] at h
    linarith only [h,hLog4]
  have hPow : (s^(1/6:ℝ))^2 = s^(1/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hs]
    norm_num
  have hRoot : s^(1/6:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := by
    apply (sq_le_sq₀ (Real.rpow_nonneg hs _) (Real.sqrt_nonneg _)).mp
    rw [hPow,Real.sq_sqrt (by positivity)]
    linarith only [hk]
  rw [curvatureIterationAspect,Real.rpow_def_of_pos hδ]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hLogδ (Real.sqrt_nonneg ((k:ℝ)+1))
  nlinarith only [h,hRoot]

theorem eventually_curvatureIterationLast_aspect_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ {δ₀ : ℝ}, (Real.log (n:ℝ))⁻¹ ≤ δ₀ → δ₀ ≤ 1/4 →
      Real.exp ((Real.log (n:ℝ))^(1/6:ℝ)) ≤
        curvatureIterationAspect δ₀ (curvatureIterationLast δ₀ n) ∧
      curvatureIterationAspect δ₀ (curvatureIterationLast δ₀ n) ≤
        Real.exp (Real.sqrt (Real.log (n:ℝ))) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_curvatureIteration_width_lower,eventually_curvatureIterationLast_lower,
    hLog.eventually_ge_atTop 1] with n hWidth hLast hLog₁
  intro δ₀ hLow hHigh
  have hδ : 0 < δ₀ := (inv_pos.mpr (zero_lt_one.trans_le hLog₁)).trans_le hLow
  have hδ₁ : δ₀ ≤ 1 := hHigh.trans (by norm_num)
  have hStart := hWidth hLow hδ₁ 0 (by
    simpa only [Function.comp_def, Nat.cast_zero] using mul_nonneg (by norm_num : (0:ℝ)≤2)
      (Real.rpow_nonneg (zero_le_one.trans hLog₁) (1/3:ℝ)))
  exact ⟨curvatureIterationAspect_lower_of_index hδ hHigh (zero_le_one.trans hLog₁)
      (hLast hLow hδ₁),
    curvatureIterationAspect_upper_of_width hδ (curvatureIterationLast_width hδ hδ₁ hStart)⟩

end

end AggarwalHuang
