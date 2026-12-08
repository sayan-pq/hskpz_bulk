import AggarwalHuang.CurvatureIterationAspectBounds

/-!
# Uniform logarithmic bounds for boundary perturbations
-/

namespace AggarwalHuang

noncomputable section

theorem exists_curvatureBoundary_log_budget {c₀ : ℝ} (hc : 0 < c₀) (C₀ : ℝ) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A ≥ A₀, ∀ J : ℝ, 1 ≤ J →
      (3/4:ℝ)*Real.log (5*C₀)+80*A+J*Real.log 16 ≤
        (3*c₀/8)*Real.exp (A*Real.sqrt J) := by
  let D := (3/4:ℝ)*|Real.log (5*C₀)|+Real.log 16
  have hD : 0 < D := by
    dsimp only [D]
    exact add_pos_of_nonneg_of_pos (by positivity) (Real.log_pos (by norm_num))
  let A₀ := max 1 (max (2560/(3*c₀)) (Real.sqrt (32*D/(3*c₀))))
  have hA₀ : 1 ≤ A₀ := le_max_left _ _
  refine ⟨A₀,hA₀,fun A hA J hJ => ?_⟩
  have hA₁ : 1 ≤ A := hA₀.trans hA
  have hApos : 0 < A := zero_lt_one.trans_le hA₁
  have hLinear : 2560 ≤ 3*c₀*A := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
    have h' : 2560/(3*c₀) ≤ A := h
    simpa only [mul_comm A] using (div_le_iff₀ (by positivity : 0 < 3*c₀)).mp h'
  have hRoot : Real.sqrt (32*D/(3*c₀)) ≤ A :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hA
  have hQuadratic : 32*D ≤ 3*c₀*A^2 := by
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot 2
    rw [Real.sq_sqrt (by positivity)] at hSq
    have h := (div_le_iff₀ (by positivity : 0 < 3*c₀)).mp hSq
    nlinarith only [h]
  have hLinear' := mul_le_mul_of_nonneg_right hLinear hApos.le
  have hBudget : (3/4:ℝ)*|Real.log (5*C₀)|+80*A+Real.log 16 ≤ (3*c₀/16)*A^2 := by
    dsimp only [D] at hQuadratic
    nlinarith only [hQuadratic,hLinear']
  have hBase : 0 ≤ (3/4:ℝ)*|Real.log (5*C₀)|+80*A := by positivity
  have hJBase := mul_le_mul_of_nonneg_right hJ hBase
  have hJBudget := mul_le_mul_of_nonneg_right hBudget (zero_le_one.trans hJ)
  have hExp := Real.pow_div_factorial_le_exp (A*Real.sqrt J)
    (mul_nonneg hApos.le (Real.sqrt_nonneg J)) 2
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    mul_one] at hExp
  have hSq : (A*Real.sqrt J)^2 = A^2*J := by
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hJ)]
  rw [hSq] at hExp
  have hExp' := mul_le_mul_of_nonneg_left hExp (show 0 ≤ 3*c₀/8 by positivity)
  have hLog : (3/4:ℝ)*Real.log (5*C₀) ≤ (3/4:ℝ)*|Real.log (5*C₀)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  nlinarith only [hJBase,hJBudget,hExp',hLog]

end

end AggarwalHuang
