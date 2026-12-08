import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Comparing exponential and cubic-logarithmic tails
-/

namespace AggarwalHuang

open Filter

theorem eventually_logCube_le_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, (Real.log (k : ℝ))^3 ≤ c*(k : ℝ) := by
  have hCast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hAsym :=
    hCast.eventually ((isLittleO_log_rpow_rpow_atTop (s := 1) ((3 : ℕ) : ℝ) zero_lt_one).bound hc)
  filter_upwards [hAsym, eventually_ge_atTop (1 : ℕ)] with k hk hk₁
  have hOne : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁
  change ‖Real.log (k : ℝ) ^ ((3 : ℕ) : ℝ)‖ ≤ c * ‖(k : ℝ) ^ (1 : ℝ)‖ at hk
  rw [Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hOne) _),
    Real.norm_of_nonneg (zero_le_one.trans hOne)] at hk
  exact hk

/-- An exponentially decreasing sequence is bounded by a fixed multiple
of the cubic-logarithmic tail, uniformly over the integer scale. -/
theorem exists_exp_le_exp_neg_logCube_tail {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ,
      Real.exp (-c*(k : ℝ)) ≤ K * Real.exp (-((Real.log (k : ℝ))^3)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_logCube_le_linear hc)
  let K := Real.exp ((Real.log ((N+1 : ℕ) : ℝ))^3)
  have hN₁ : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hK : 1 ≤ K := by
    dsimp only [K]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (pow_nonneg (Real.log_nonneg hN₁) _)
  refine ⟨K,hK,?_⟩
  intro k
  by_cases hk : N ≤ k
  · have hExponents : -c*(k : ℝ) ≤ -((Real.log (k : ℝ))^3) := by
      linarith only [hN k hk]
    exact (Real.exp_le_exp.mpr hExponents).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) hK)
  · have hOne : Real.exp (-c*(k : ℝ)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _))
    refine hOne.trans ?_
    have hLog : (Real.log (k : ℝ))^3 ≤ (Real.log ((N+1 : ℕ) : ℝ))^3 := by
      by_cases h0 : k = 0
      · rw [h0, Nat.cast_zero, Real.log_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)]
        exact pow_nonneg (Real.log_nonneg hN₁) _
      · have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hkN : (k : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by
          exact_mod_cast ((le_of_not_ge hk).trans (Nat.le_succ N))
        exact pow_le_pow_left₀ (Real.log_nonneg hk₁)
          (Real.log_le_log (zero_lt_one.trans_le hk₁) hkN) _
    dsimp only [K]
    rw [← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [hLog])

end AggarwalHuang
