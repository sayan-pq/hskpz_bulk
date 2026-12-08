import AggarwalHuang.CurvatureIterationScales

/-!
# Rank retention through the curvature iteration
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_curvatureIterationHeight_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ Real.sqrt (Real.log (n:ℝ)) →
      2*(n:ℝ)^(-ε) ≤ curvatureIterationHeight k := by
  have hLog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLog2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  let T := 1+3*Real.log 4/ε
  have hT : 0 < T := by dsimp only [T]; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually_ge_atTop (T^2),eventually_gt_atTop (0:ℕ)] with n hn hn₀
  dsimp only [Function.comp_apply] at hn
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn₀
  let s := Real.sqrt (Real.log (n:ℝ))
  have hLog₀ : 0 ≤ Real.log (n:ℝ) := (sq_nonneg T).trans hn
  have hSq : s^2 = Real.log (n:ℝ) := Real.sq_sqrt hLog₀
  have hS : T ≤ s := by
    apply (sq_le_sq₀ hT.le (Real.sqrt_nonneg (Real.log (n:ℝ)))).mp
    rwa [hSq]
  have hS₁ : 1 ≤ s := by
    dsimp only [T] at hS
    have hPos : 0 ≤ 3*Real.log 4/ε := by positivity
    linarith only [hS,hPos]
  have hThreshold : 3*Real.log 4 ≤ ε*s := by
    have h : 3*Real.log 4/ε ≤ s := by dsimp only [T] at hS; linarith only [hS]
    simpa only [mul_comm] using (div_le_iff₀ hε).mp h
  have hBudget : (s+1)*Real.log 4+Real.log 2 ≤ ε*Real.log (n:ℝ) := by
    have hSmall := mul_nonneg (sub_nonneg.mpr hS₁) hLog4.le
    have hLarge := mul_le_mul_of_nonneg_right hThreshold (Real.sqrt_nonneg (Real.log (n:ℝ)))
    change 3*Real.log 4*s ≤ ε*s*s at hLarge
    have hSqε := congrArg (fun x => ε*x) hSq
    nlinarith only [hSmall,hLarge,hLog2,hSqε]
  intro k hk
  rw [← Real.exp_log (curvatureIterationHeight_pos k),log_curvatureIterationHeight,
    ← Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hN,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hIndex := mul_le_mul_of_nonneg_right (add_le_add_left hk 1) hLog4.le
  dsimp only [s] at hBudget hIndex
  linarith only [hBudget,hIndex]

theorem eventually_curvatureIterationRank_ratio_lower {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ Real.sqrt (Real.log (n:ℝ)) →
      (n:ℝ)^(-ε) ≤ (curvatureIterationRank n k:ℝ)/(n:ℝ) := by
  filter_upwards [eventually_curvatureIterationHeight_lower hε,eventually_ge_atTop (1:ℕ)] with n hn hn₁
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hN₁ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hMass : 1 ≤ (n:ℝ)^(-ε)*(n:ℝ) := by
    calc
      1 ≤ (n:ℝ)^(1-ε) := Real.one_le_rpow hN₁ (by linarith only [hε'])
      _ = _ := by rw [show (1:ℝ)-ε = -ε+1 by ring,Real.rpow_add hN,Real.rpow_one]
  intro k hk
  apply (le_div_iff₀ hN).mpr
  have hFloor := (Nat.lt_floor_add_one (curvatureIterationHeight k*(n:ℝ))).le
  have hHeight := mul_le_mul_of_nonneg_right (hn k hk) hN.le
  change curvatureIterationHeight k*(n:ℝ) ≤ (curvatureIterationRank n k:ℝ)+1 at hFloor
  nlinarith only [hFloor,hHeight,hMass]

theorem eventually_curvatureIterationRank_paper_lower :
    ∀ᶠ n : ℕ in atTop, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ 1 → ∀ k : ℕ,
      3*curvatureMeshScale n ≤ curvatureIterationWidth δ₀ k →
      (n:ℝ)^(-(1/25000:ℝ)) ≤ (curvatureIterationRank n k:ℝ)/(n:ℝ) := by
  filter_upwards [eventually_curvatureIterationRank_ratio_lower
    (by norm_num : (0:ℝ)<1/25000) (by norm_num : (1/25000:ℝ)≤1)] with n hn
  intro δ₀ hδ hδ' k hk
  exact hn k (curvatureIteration_index_le_sqrt_log hδ hδ' hk)

end

end AggarwalHuang
