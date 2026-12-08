import AggarwalHuang.CurvatureIterationTotalBudget

/-!
# Scalar parameter inequalities for the curvature rectangles
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem tendsto_rpow_mul_stretchedExponential {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (q : ℝ) :
    Tendsto (fun z : ℝ => z^q*Real.exp (-a*z^p)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q/p) a ha).comp (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  change (z^p)^(q/p)*Real.exp (-a*z^p) = _
  rw [← Real.rpow_mul hz]
  congr 2
  field_simp [hp.ne']

theorem exists_curvature_parameter_log_bound {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ z ≥ Z, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      5*C₀*Real.exp (-(c₀/2)*z^(1/80:ℝ)) ≤ θ → |Real.log θ|^20 ≤ (4/3:ℝ)*z := by
  let D := c₀/2+|Real.log (5*C₀)|
  have hD : 0 < D := by dsimp only [D]; positivity
  have hPower := eventually_realPower_separation (p := (1/4:ℝ)) (q := 1)
    (C := (4/3:ℝ)/D^20) (by norm_num) (by positivity)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (hPower.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨Z,(hZ Z le_rfl).2,fun z hz θ hθ hθ₁ hLower => ?_⟩
  have hz₁ := (hZ z hz).2
  have hzPos : 0 < z := zero_lt_one.trans_le hz₁
  have hP : 1 ≤ z^(1/80:ℝ) := Real.one_le_rpow hz₁ (by norm_num)
  have hLog := Real.log_le_log (mul_pos (by positivity : 0 < 5*C₀) (Real.exp_pos _)) hLower
  rw [Real.log_mul (by positivity : (5*C₀:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp] at hLog
  have hAbs : |Real.log θ| ≤ D*z^(1/80:ℝ) := by
    rw [abs_of_nonpos (Real.log_nonpos hθ.le hθ₁)]
    have hConst := mul_le_mul_of_nonneg_left hP (abs_nonneg (Real.log (5*C₀)))
    have hNeg := neg_le_abs (Real.log (5*C₀))
    dsimp only [D]
    nlinarith only [hLog,hConst,hNeg]
  have hPow := pow_le_pow_left₀ (abs_nonneg _) hAbs 20
  have hRPow : (z^(1/80:ℝ))^20 = z^(1/4:ℝ) := by
    rw [← Real.rpow_mul_natCast hzPos.le]
    norm_num
  rw [mul_pow,hRPow] at hPow
  have hBudget : D^20*z^(1/4:ℝ) ≤ (4/3:ℝ)*z := by
    have h := mul_le_mul_of_nonneg_left (hZ z hz).1 (pow_nonneg hD.le 20)
    simp only [Real.rpow_one] at h
    convert h using 1
    field_simp [hD.ne']
  exact hPow.trans hBudget

theorem exists_curvature_parameter_product_bound {c₀ C₀ ε : ℝ} (hc : 0 < c₀) (hε : 0 < ε) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ z ≥ Z,
      (5*C₀*Real.exp (-(c₀/2)*z^(1/80:ℝ)))*z^(10000:ℕ) ≤ ε := by
  have h := (tendsto_rpow_mul_stretchedExponential (by positivity : 0 < c₀/2)
    (by norm_num : (0:ℝ)<1/80) 10000).const_mul (5*C₀)
  simp only [mul_zero] at h
  have hBound := h.eventually_le_const hε
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (hBound.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨Z,(hZ Z le_rfl).2,fun z hz => ?_⟩
  have h := (hZ z hz).1
  rw [show (10000:ℝ)=((10000:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  convert h using 1
  ring

end

end AggarwalHuang
