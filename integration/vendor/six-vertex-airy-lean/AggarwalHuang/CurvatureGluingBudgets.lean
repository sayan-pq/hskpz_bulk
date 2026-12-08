import AggarwalHuang.CurvatureCutoffBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The error budget for gluing the local curvature profiles
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def curvatureMeshScale (n : ℕ) : ℝ := Real.exp (-Real.sqrt (Real.log (n:ℝ)))

theorem eventually_curvatureMeshScale_error :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(-(13/15:ℝ)) / curvatureMeshScale n^2 ≤ (Real.log (n:ℝ))^(-(1/3:ℝ)) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hN
  have hSmall := (isLittleO_log_rpow_rpow_atTop (1/3) (by norm_num : (0:ℝ)<13/30)).bound one_pos
  have hSmall' := hN.eventually hSmall
  filter_upwards [hLog.eventually_gt_atTop 100,hN.eventually_gt_atTop 1,hSmall'] with n hLarge hn hCompare
  let l := Real.log (n:ℝ)
  have hl : 100 < l := hLarge
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans hn
  have hroot := Real.sq_sqrt (show 0 ≤ l by linarith)
  have hBound : 2*Real.sqrt l ≤ (13/30:ℝ)*l := by
    have hS := Real.sqrt_nonneg l
    have hS₀ : 10 ≤ Real.sqrt l := by nlinarith only [hroot,hS,hl]
    have hProd := mul_nonneg (show 0 ≤ Real.sqrt l by positivity)
      (show 0 ≤ (13/30:ℝ)*Real.sqrt l-2 by linarith)
    nlinarith only [hProd,hroot]
  have hExp : (n:ℝ)^(-(13/15:ℝ))/curvatureMeshScale n^2 ≤ (n:ℝ)^(-(13/30:ℝ)) := by
    rw [curvatureMeshScale,Real.rpow_def_of_pos hn₀,Real.rpow_def_of_pos hn₀,
      ← Real.exp_nat_mul,← Real.exp_sub,Real.exp_le_exp]
    change l*(-(13/15:ℝ))-(2:ℝ)*(-Real.sqrt l) ≤ l*(-(13/30:ℝ))
    linarith only [hBound]
  have hLogPos : 0 < Real.log (n:ℝ) := by change 0 < l; linarith only [hl]
  have hComp : (Real.log (n:ℝ))^(1/3:ℝ) ≤ (n:ℝ)^(13/30:ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLogPos.le _),Real.norm_of_nonneg
      (Real.rpow_nonneg hn₀.le _),one_mul] using hCompare
  refine hExp.trans ?_
  rw [Real.rpow_neg hn₀.le,Real.rpow_neg hLogPos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hLogPos _) hComp

theorem exists_small_curvature_delta {C : ℝ} (hC : 0 < C) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0:ℝ) δ₀, C*δ^(1/6:ℝ) ≤ δ^(1/8:ℝ) := by
  let δ₀ := (1/(C+1))^(24:ℕ)
  have hD : 0 < δ₀ := pow_pos (by positivity) _
  refine ⟨δ₀,hD,fun δ hδ => ?_⟩
  have hPow : δ^(1/24:ℝ) ≤ 1/(C+1) := by
    calc
      _ ≤ δ₀^(1/24:ℝ) := Real.rpow_le_rpow hδ.1.le hδ.2.le (by norm_num)
      _ = _ := by
        dsimp only [δ₀]
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
  have hCoeff : C*δ^(1/24:ℝ) ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hPow hC.le
    have hL : C*(1/(C+1)) ≤ 1 := by
      rw [mul_one_div,div_le_one (by positivity)]
      linarith only [hC]
    exact H.trans hL
  calc
    C*δ^(1/6:ℝ) = (C*δ^(1/24:ℝ))*δ^(1/8:ℝ) := by
      rw [mul_assoc,← Real.rpow_add hδ.1]
      norm_num
    _ ≤ _ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hδ.1.le _)

theorem eventually_curvature_log_budget (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (2*C)*(Real.log (n:ℝ))^(-(1/3:ℝ)) ≤ (Real.log (n:ℝ))^(-(1/4:ℝ)) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp hLog
  filter_upwards [hLog.eventually_gt_atTop 1,hPow.eventually_gt_atTop (2*C)] with n hLog hPow
  have hp : 0 < Real.log (n:ℝ) := zero_lt_one.trans hLog
  calc
    _ ≤ (Real.log (n:ℝ))^(1/12:ℝ)*(Real.log (n:ℝ))^(-(1/3:ℝ)) :=
      mul_le_mul_of_nonneg_right hPow.le (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem exists_curvatureGluing_budget {C : ℝ} (hC : 0 < C) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0:ℝ) δ₀, ∀ᶠ n : ℕ in atTop,
      C*((n:ℝ)^(-(13/15:ℝ))/curvatureMeshScale n^2+
        (δ^(1/6:ℝ)+(Real.log (n:ℝ))^(-(1/3:ℝ)))) ≤
      δ^(1/8:ℝ)+(Real.log (n:ℝ))^(-(1/4:ℝ)) := by
  obtain ⟨δ₀,hδ₀,hDelta⟩ := exists_small_curvature_delta hC
  refine ⟨δ₀,hδ₀,fun δ hδ => ?_⟩
  filter_upwards [eventually_curvatureMeshScale_error,eventually_curvature_log_budget C]
    with n hn hLog
  have h := mul_le_mul_of_nonneg_left hn hC.le
  have hδBound := hDelta δ hδ
  nlinarith only [h,hLog,hδBound]

end

end AggarwalHuang
