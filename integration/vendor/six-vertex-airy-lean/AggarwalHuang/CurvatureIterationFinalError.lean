import AggarwalHuang.CurvatureDoubleExponentialBudget

/-!
# The last-step error bound in Lemma 17.5
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_curvatureIterationLast_error {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∀ᶠ n : ℕ in atTop, ∀ {δ₀ : ℝ}, (Real.log (n:ℝ))⁻¹ ≤ δ₀ → δ₀ ≤ 1/4 →
      curvatureIterationBoundaryError c₀ C₀ δ₀ (curvatureIterationLast δ₀ n-1) ≤
        curvatureIterationError c₀ C₀ δ₀ n (curvatureIterationLast δ₀ n-1) ∧
      curvatureIterationError c₀ C₀ δ₀ n (curvatureIterationLast δ₀ n-1) ≤ 2*(n:ℝ)^(-(13/15:ℝ)) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPower := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp hLog
  have hDecay := eventually_doubleExponential_decay (a := c₀/2) (b := (1/160:ℝ))
    (p := (1/6:ℝ)) (q := (13/15:ℝ)) (C := 5*C₀)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) (by positivity)
  filter_upwards [eventually_curvatureIterationLast_lower,hLog.eventually hDecay,
    hLog.eventually_gt_atTop 0,hPower.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)]
    with n hLast hDecay hLog₀ hPower hn
  intro δ₀ hLow hHigh
  let K := curvatureIterationLast δ₀ n
  let s := Real.log (n:ℝ)
  change 2 ≤ s^(1/3:ℝ) at hPower
  have hs : 0 < s := hLog₀
  have hδ : 0 < δ₀ := (inv_pos.mpr hs).trans_le hLow
  have hK : s^(1/3:ℝ) ≤ (K:ℝ) := hLast hLow (hHigh.trans (by norm_num))
  have hKN : 1 ≤ K := by
    have h : (1:ℝ) ≤ K := by linarith only [hK,hPower]
    exact_mod_cast h
  have hIndex : s^(1/3:ℝ) ≤ 2*(((K-1:ℕ):ℝ)+1) := by
    rw [Nat.cast_sub hKN,Nat.cast_one]
    nlinarith only [hK,hPower]
  have hAspect := curvatureIterationAspect_lower_of_half_index hδ hHigh hs.le hIndex
  have hAspectPow : Real.exp ((1/160:ℝ)*s^(1/6:ℝ)) ≤
      (curvatureIterationAspect δ₀ (K-1))^(1/80:ℝ) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hAspect (by norm_num : (0:ℝ) ≤ 1/80)
    rw [← Real.exp_mul] at h
    convert h using 1
    congr 1
    ring
  have hBoundary : curvatureIterationBoundaryError c₀ C₀ δ₀ (K-1) ≤ (n:ℝ)^(-(13/15:ℝ)) := by
    calc
      _ ≤ 5*C₀*Real.exp (-(c₀/2)*Real.exp ((1/160:ℝ)*s^(1/6:ℝ))) := by
        unfold curvatureIterationBoundaryError
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        exact mul_le_mul_of_nonpos_left hAspectPow (by linarith only [hc])
      _ ≤ Real.exp (-(13/15:ℝ)*s) := hDecay
      _ = _ := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast hn : 0 < (n:ℝ))]
        congr 1
        ring
  constructor
  · exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · change curvatureIterationBoundaryError c₀ C₀ δ₀ (K-1)+(n:ℝ)^(-(13/15:ℝ)) ≤ _
    linarith only [hBoundary]

end

end AggarwalHuang
