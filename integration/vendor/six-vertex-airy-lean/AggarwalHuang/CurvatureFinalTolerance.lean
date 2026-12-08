import AggarwalHuang.CurvatureFinalDerivativeError
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The tolerance in the final local curvature approximation
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem exists_curvatureFinal_small_tolerance {C : ℝ} (hC : 0 ≤ C) :
    ∃ d > 0, d ≤ 1/4 ∧ ∀ x ∈ Ioo (0:ℝ) d,
      8*C*Real.sqrt x+x^2 ≤ x^(1/3:ℝ)/2 := by
  let q := 1/(32*(C+1))
  let d := min (1/4:ℝ) (q^6)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hd : 0 < d := lt_min (by norm_num) (pow_pos hq _)
  refine ⟨d,hd,min_le_left _ _,fun x hx => ?_⟩
  have hxQuarter : x ≤ 1/4 := hx.2.le.trans (min_le_left _ _)
  have hxOne : x ≤ 1 := hxQuarter.trans (by norm_num)
  have hPow : x^(1/6:ℝ) ≤ q := by
    calc
      _ ≤ (q^6)^(1/6:ℝ) := Real.rpow_le_rpow hx.1.le
        (hx.2.le.trans (min_le_right _ _)) (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul hq.le]; norm_num
  have hCoeff : 8*C*x^(1/6:ℝ) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ 8*C)).trans ?_
    dsimp only [q]
    rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 32*(C+1))]
    linarith only [hC]
  have hRoot : 8*C*Real.sqrt x ≤ x^(1/3:ℝ)/4 := by
    have h := mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hx.1.le (1/3:ℝ))
    calc
      _ = (8*C*x^(1/6:ℝ))*x^(1/3:ℝ) := by
        have hId : Real.sqrt x = x^(1/6:ℝ)*x^(1/3:ℝ) := by
          rw [← Real.rpow_add hx.1,Real.sqrt_eq_rpow]
          norm_num
        rw [hId]
        ring
      _ ≤ _ := by convert h using 1 <;> ring
  have hSquare : x^2 ≤ x^(1/3:ℝ)/4 := by
    have h := mul_le_mul (Real.self_le_rpow_of_le_one hx.1.le hxOne (by norm_num : (1/3:ℝ)≤1))
      hxQuarter hx.1.le (Real.rpow_nonneg hx.1.le _)
    nlinarith only [h]
  linarith only [hRoot,hSquare]

theorem eventually_curvatureFinal_noise_tolerance :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(-(1/2:ℝ)) ≤ (Real.log (n:ℝ))^(-(1/3:ℝ))/4 := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hN
  have hSmall := (isLittleO_log_rpow_rpow_atTop (1/3)
    (by norm_num : (0:ℝ)<1/2)).bound (by norm_num : (0:ℝ)<1/4)
  filter_upwards [hN.eventually hSmall,hLog.eventually_gt_atTop 0,
    hN.eventually_gt_atTop 0] with n hn hLog₀ hn₀
  change 0 < Real.log (n:ℝ) at hLog₀
  have hBound : (Real.log (n:ℝ))^(1/3:ℝ) ≤ (n:ℝ)^(1/2:ℝ)/4 := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLog₀.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _),div_eq_mul_inv,one_mul,mul_comm] using hn
  have hFour : 4*(Real.log (n:ℝ))^(1/3:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    linarith only [hBound]
  have h := inv_anti₀ (mul_pos (by norm_num : (0:ℝ)<4)
    (Real.rpow_pos_of_pos hLog₀ _)) hFour
  rw [← Real.rpow_neg hn₀.le,mul_inv,← Real.rpow_neg hLog₀.le] at h
  convert h using 1 <;> ring

theorem curvatureInitialTolerance_third_power_bound {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (curvatureInitialTolerance δ n)^(1/3:ℝ) ≤
      δ^(1/6:ℝ)+(Real.log (n:ℝ))^(-(1/3:ℝ)) := by
  have h := Real.rpow_add_le_add_rpow (Real.sqrt_nonneg δ)
    (inv_nonneg.mpr (Real.log_natCast_nonneg n))
    (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)≤1)
  change (curvatureInitialTolerance δ n)^(1/3:ℝ) ≤ _ at h
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hδ,Real.inv_rpow (Real.log_natCast_nonneg n),
    ← Real.rpow_neg (Real.log_natCast_nonneg n)] at h
  norm_num at h
  exact h

theorem exists_curvatureFinal_tolerance_budget {C : ℝ} (hC : 0 ≤ C) :
    ∃ c > 0, c < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Ioo (0:ℝ) c,
      8*C*Real.sqrt (curvatureInitialTolerance δ n)+(n:ℝ)^(-(1/2:ℝ))+δ ≤
        δ^(1/6:ℝ)+(Real.log (n:ℝ))^(-(1/3:ℝ)) := by
  obtain ⟨d,hd,hdQuarter,hSmall⟩ := exists_curvatureFinal_small_tolerance hC
  let c := min (1/64:ℝ) ((d/2)^2)
  have hc : 0 < c := lt_min (by norm_num) (sq_pos_of_pos (by positivity : 0 < d/2))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hInv : Tendsto (fun n : ℕ => (Real.log (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLog
  refine ⟨c,hc,(min_le_left _ _).trans_lt (by norm_num : (1/64:ℝ)<1),?_⟩
  filter_upwards [hInv.eventually_lt_const (by positivity : 0 < d/2),
    eventually_curvatureFinal_noise_tolerance,hLog.eventually_gt_atTop 0] with n hn hNoise hLog₀
  change 0 < Real.log (n:ℝ) at hLog₀
  intro δ hδ
  let x := curvatureInitialTolerance δ n
  have hRoot : Real.sqrt δ < d/2 := by
    have hBound : δ < (d/2)^2 := hδ.2.trans_le (min_le_right _ _)
    nlinarith only [hBound,Real.sq_sqrt hδ.1.le,Real.sqrt_nonneg δ,hd]
  have hx : 0 < x := by
    dsimp only [x,curvatureInitialTolerance]
    positivity
  have hxSmall : x < d := by
    dsimp only [x,curvatureInitialTolerance]
    linarith only [hRoot,hn]
  have hSquare : δ ≤ x^2 := by
    have hRootLe : Real.sqrt δ ≤ x := le_add_of_nonneg_right
      (inv_nonneg.mpr hLog₀.le)
    nlinarith only [hRootLe,Real.sq_sqrt hδ.1.le,Real.sqrt_nonneg δ,hx]
  have hMain := hSmall x ⟨hx,hxSmall⟩
  have hNoise' : (n:ℝ)^(-(1/2:ℝ)) ≤ x^(1/3:ℝ)/4 := by
    refine hNoise.trans (div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℝ)≤4))
    calc
      _ = ((Real.log (n:ℝ))⁻¹)^(1/3:ℝ) := by
        rw [Real.inv_rpow hLog₀.le,Real.rpow_neg hLog₀.le]
      _ ≤ _ := Real.rpow_le_rpow (inv_nonneg.mpr hLog₀.le)
        (le_add_of_nonneg_left (Real.sqrt_nonneg δ)) (by norm_num)
  refine le_trans ?_ (curvatureInitialTolerance_third_power_bound hδ.1.le n)
  change 8*C*Real.sqrt x+(n:ℝ)^(-(1/2:ℝ))+δ ≤ x^(1/3:ℝ)
  nlinarith only [hMain,hNoise',hSquare,Real.rpow_nonneg hx.le (1/3:ℝ)]

end

end AggarwalHuang
