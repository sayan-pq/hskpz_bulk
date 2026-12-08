import AggarwalHuang.PolynomialGaussianTailLimit
import Mathlib.Analysis.SpecificLimits.Basic

namespace AggarwalHuang
open Filter
open scoped Topology
noncomputable section

 theorem tendsto_real_gap_cap_budget_zero {α : Type*} {l : Filter α}
    (L h W : α → ℝ) (hL : Tendsto L l atTop) {C S B CW t : ℝ}
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hB : 0 ≤ B) (ht : 0 < t)
    (hGrowth : ∀ᶠ q in l,0 ≤ h q ∧ h q ≤ 1 ∧ 0 ≤ W q ∧ W q ≤ CW*(1+L q)^2) :
    Tendsto (fun q => h q*(4*C/(L q)^2)*(S+Real.exp (-(L q)^2/(16*t))*B*W q)) l (𝓝 0) := by
  let D := fun q => 4*C*S*(L q)⁻¹^2+(4*C*B*CW)*(1+L q)^2*Real.exp (-(1/(16*t))*(L q)^2)
  have hInv := (tendsto_inv_atTop_zero.comp hL).pow 2
  have hD : Tendsto D l (𝓝 0) := by
    have h₁ := hInv.const_mul (4*C*S)
    have h₂ := tendsto_polynomial_gaussian_budget L hL (4*C*B*CW) 2 (show 0 < 1/(16*t) by positivity)
    simpa [D,Function.comp_apply] using h₁.add h₂
  apply squeeze_zero' ?_ ?_ hD
  · filter_upwards [hGrowth,hL.eventually_ge_atTop 1] with q hq hLq
    exact mul_nonneg (mul_nonneg hq.1 (div_nonneg (by positivity) (sq_nonneg _)))
      (add_nonneg hS (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hB) hq.2.2.1))
  · filter_upwards [hGrowth,hL.eventually_ge_atTop 1] with q hq hLq
    have hL0 : 0 < L q := zero_lt_one.trans_le hLq
    have hInv0 : 0 ≤ (L q)^2 := sq_nonneg _
    have hInv1 : 1/(L q)^2 ≤ 1 := (div_le_one (sq_pos_of_pos hL0)).mpr
      (by nlinarith only [hLq,sq_nonneg (L q-1)])
    have hA : 0 ≤ 4*C/(L q)^2 := by positivity
    have hE : 0 ≤ Real.exp (-(L q)^2/(16*t)) := Real.exp_nonneg _
    have hN : 0 ≤ S+Real.exp (-(L q)^2/(16*t))*B*W q :=
      add_nonneg hS (mul_nonneg (mul_nonneg hE hB) hq.2.2.1)
    have hh := mul_le_mul_of_nonneg_right hq.2.1 (mul_nonneg hA hN)
    have hW := mul_le_mul_of_nonneg_left hq.2.2.2 (mul_nonneg hE hB)
    have hInvB : (4*C/(L q)^2)*(Real.exp (-(L q)^2/(16*t))*B*W q) ≤
        (4*C)*(Real.exp (-(L q)^2/(16*t))*B*(CW*(1+L q)^2)) := by
      have hCoef : 4*C/(L q)^2 ≤ 4*C := by
        have h := mul_le_mul_of_nonneg_left hInv1 (show 0 ≤ 4*C by positivity)
        simpa only [mul_one,mul_one_div] using h
      exact mul_le_mul hCoef hW (mul_nonneg (mul_nonneg hE hB) hq.2.2.1) (by positivity)
    have hSum := add_le_add_right hInvB ((4*C/(L q)^2)*S)
    dsimp only [D]
    have hEq : -(L q)^2/(16*t)= -(1/(16*t))*(L q)^2 := by ring
    rw [hEq] at hh hSum
    have hMain : h q*(4*C/(L q)^2)*(S+Real.exp (-(1/(16*t))*(L q)^2)*B*W q) ≤
        (4*C/(L q)^2)*(S+Real.exp (-(1/(16*t))*(L q)^2)*B*W q) := by
      nlinarith only [hh]
    rw [hEq]
    apply hMain.trans
    calc
      _ = (4*C/(L q)^2)*S+(4*C/(L q)^2)*(Real.exp (-(1/(16*t))*(L q)^2)*B*W q) := by ring
      _ ≤ _ := hSum
      _ = _ := by simp only [div_eq_mul_inv,inv_pow];ring

end
end AggarwalHuang
