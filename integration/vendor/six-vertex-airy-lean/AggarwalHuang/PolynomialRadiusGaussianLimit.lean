import AggarwalHuang.PolynomialGaussianTailLimit

/-! # Polynomial contour radius and velocity mass are absorbed by a strip Gaussian -/
namespace AggarwalHuang
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem tendsto_polynomial_radius_velocity_gaussian
    {α : Type*} {l : Filter α} (L X W : α → ℝ) (hL : Tendsto L l atTop)
    {CX CW c : ℝ} (hCX : 0 ≤ CX) (hc : 0 < c) (d p k : ℕ)
    (hGrowth : ∀ᶠ q in l,0 ≤ X q ∧ X q ≤ CX*(1+L q)^d ∧
      0 ≤ W q ∧ W q ≤ CW*(1+L q)^k) :
    Tendsto (fun q => (2+X q)^p*W q*Real.exp (-c*(L q)^2)) l (𝓝 0) := by
  have hLimit := tendsto_polynomial_gaussian_budget L hL ((2+CX)^p*CW) (d*p+k) hc
  apply squeeze_zero' ?_ ?_ hLimit
  · filter_upwards [hGrowth] with q hq
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hq.1] : 0 ≤ 2+X q) p) hq.2.2.1) (Real.exp_nonneg _)
  · filter_upwards [hGrowth,hL.eventually_ge_atTop 0] with q hq hLq
    have hOne : 1 ≤ (1+L q)^d := one_le_pow₀ (by linarith only [hLq])
    have hRise : 2+X q ≤ (2+CX)*(1+L q)^d := by
      have h := mul_le_mul_of_nonneg_left hOne (by norm_num : (0:ℝ)≤2)
      nlinarith only [hq.2.1,h]
    have hPow := pow_le_pow_left₀ (by linarith only [hq.1] : 0 ≤ 2+X q) hRise p
    rw [mul_pow,←pow_mul] at hPow
    have hProduct := mul_le_mul hPow hq.2.2.2 hq.2.2.1
      (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 2+CX) p) (pow_nonneg (by linarith only [hLq] : 0 ≤ 1+L q) (d*p)))
    have hPoly : (2+X q)^p*W q ≤ ((2+CX)^p*CW)*(1+L q)^(d*p+k) :=
      hProduct.trans_eq (by rw [pow_add];ring)
    exact mul_le_mul_of_nonneg_right hPoly (Real.exp_nonneg _)

end
end AggarwalHuang
