import AggarwalHuang.CurvatureIterationParameterScalar
import AggarwalHuang.CurvatureLocalProbability

/-!
# Neighboring aspect ratios in the curvature iteration
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem curvatureIterationAspect_previous_bounds {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    δ₀⁻¹ ≤ curvatureIterationAspect δ₀ (k-1) ∧
      curvatureIterationAspect δ₀ (k-1) ≤ curvatureIterationAspect δ₀ k ∧
      curvatureIterationAspect δ₀ k ≤ (curvatureIterationAspect δ₀ (k-1))^2 := by
  have hkReal : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hPrevious : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by rw [Nat.cast_sub hk,Nat.cast_one]; ring
  have hRoot : Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt (k:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg k),hkReal]
  have hOne : 1 ≤ Real.sqrt (k:ℝ) := Real.one_le_sqrt.mpr hkReal
  refine ⟨?_,monotone_curvatureIterationAspect hδ hδ₁ (Nat.sub_le _ _),?_⟩
  · rw [curvatureIterationAspect,hPrevious,← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ₁
    linarith only [hOne]
  · unfold curvatureIterationAspect
    rw [hPrevious,← Real.rpow_mul_natCast hδ.le]
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ₁
    norm_num only [Nat.cast_ofNat]
    linarith only [hRoot]

theorem eventually_curvatureIteration_parameter_noise {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℝ, 0 ≤ L → L ≤ Real.exp (Real.sqrt (Real.log (n:ℝ))) →
      (n:ℝ)^(-(13/15:ℝ))*L^(5000:ℕ) ≤ ε := by
  have hExp := eventually_exp_sqrt_log_le_rpow (p := (13/150000:ℝ)) (by norm_num)
  have hNoise := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<13/30)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hExp,hNoise.eventually_le_const hε,
    eventually_gt_atTop (0:ℕ)] with n hn hSmall hn₀
  intro L hL hBound
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have hPow := pow_le_pow_left₀ hL (hBound.trans hn) 5000
  have hExponent : ((n:ℝ)^(13/150000:ℝ))^5000 = (n:ℝ)^(13/30:ℝ) := by
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  rw [hExponent] at hPow
  have hProduct := mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hN.le (-(13/15:ℝ)))
  have hCombine : (n:ℝ)^(-(13/15:ℝ))*(n:ℝ)^(13/30:ℝ) = (n:ℝ)^(-(13/30:ℝ)) := by
    rw [← Real.rpow_add hN]
    norm_num
  exact hProduct.trans (by simpa only [hCombine, Function.comp_def] using hSmall)

end

end AggarwalHuang
