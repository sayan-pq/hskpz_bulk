import AggarwalHuang.TallDensityBottomScales

/-!
# Uniform eventual cutoff for the finite mesh and density rounding
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

/-- An elementary logarithmic bound convenient for polynomial meshes. -/
theorem log_le_rpow_div {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    Real.log x ≤ x^p/p := by
  apply (le_div_iff₀ hp).mpr
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  rw [Real.log_rpow hx,mul_comm p] at h
  linarith only [h]

theorem eventually_tallDensityMeshBudgets {P : ℕ} (hP : 0 < P) {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ ∀ n : ℕ, k ≤ n → n ≤ P*k →
      (Real.log (n:ℝ))^3 ≤ Real.sqrt (k:ℝ) ∧
      (⌈R*Real.log ((P*k:ℕ):ℝ)*Real.sqrt (n:ℝ)⌉₊:ℝ) ≤
        R*Real.sqrt ((n:ℝ)/(k:ℝ))*(k:ℝ) := by
  let C := 12*(P:ℝ)^(1/12:ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hAt := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hAt.eventually_ge_atTop (C^3+C+1),eventually_ge_atTop (2:ℕ)] with k hkC hk
  change C^3+C+1 ≤ (k:ℝ)^(1/4:ℝ) at hkC
  refine ⟨hk,?_⟩
  intro n hkn hn
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk₀ : 0 < (k:ℝ) := zero_lt_one.trans_le hk₁
  have hP₀ : 0 < (P:ℝ) := by exact_mod_cast hP
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hPN₁ : 1 ≤ ((P*k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ P*k by omega)
  have hPN₀ : 0 < ((P*k:ℕ):ℝ) := zero_lt_one.trans_le hPN₁
  have hLog : Real.log ((P*k:ℕ):ℝ) ≤ C*(k:ℝ)^(1/12:ℝ) := by
    refine (log_le_rpow_div hPN₀ (by norm_num : 0 < (1/12:ℝ))).trans_eq ?_
    rw [Nat.cast_mul,Real.mul_rpow hP₀.le hk₀.le]
    dsimp only [C]
    ring
  have hC3 : C^3 ≤ (k:ℝ)^(1/4:ℝ) := by linarith only [hkC,hC]
  have hC1 : C+1 ≤ (k:ℝ)^(1/4:ℝ) := by linarith only [hkC,pow_nonneg hC 3]
  have hSquare : ((k:ℝ)^(1/4:ℝ))^2 = Real.sqrt (k:ℝ) := by
    rw [← Real.rpow_mul_natCast hk₀.le,Real.sqrt_eq_rpow]
    norm_num
  have hLogCube : Real.log (n:ℝ)^3 ≤ Real.sqrt (k:ℝ) := by
    have hnLog := (Real.log_le_log (zero_lt_one.trans_le hn₁) (by exact_mod_cast hn)).trans hLog
    refine (pow_le_pow_left₀ (Real.log_nonneg hn₁) hnLog 3).trans ?_
    rw [mul_pow,← Real.rpow_mul_natCast hk₀.le,show (1/12:ℝ)*(↑(3:ℕ):ℝ)=1/4 by norm_num]
    rw [← hSquare,pow_two]
    exact mul_le_mul_of_nonneg_right hC3 (Real.rpow_nonneg hk₀.le _)
  have hRoot : Real.log ((P*k:ℕ):ℝ)+1 ≤ Real.sqrt (k:ℝ) := by
    have hKq : 1 ≤ (k:ℝ)^(1/4:ℝ) := Real.one_le_rpow hk₁ (by norm_num)
    have hKsmall : (k:ℝ)^(1/12:ℝ) ≤ (k:ℝ)^(1/4:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num)
    calc
      _ ≤ C*(k:ℝ)^(1/4:ℝ)+1 := add_le_add_left
        (hLog.trans (mul_le_mul_of_nonneg_left hKsmall hC)) 1
      _ ≤ (C+1)*(k:ℝ)^(1/4:ℝ) := by linarith only [hKq]
      _ ≤ _ := by rw [← hSquare,pow_two]; exact mul_le_mul_of_nonneg_right hC1 (by positivity)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hn₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hRr : 1 ≤ R*Real.sqrt (n:ℝ) :=
    one_le_mul_of_one_le_of_one_le hR (Real.one_le_sqrt.mpr hn₁)
  have hRound : R*Real.log ((P*k:ℕ):ℝ)*Real.sqrt (n:ℝ)+1 ≤
      R*Real.sqrt (n:ℝ)*Real.sqrt (k:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hRoot (show 0 ≤ R*Real.sqrt (n:ℝ) by positivity)
    nlinarith only [h,hRr]
  refine ⟨hLogCube,?_⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ R*Real.log ((P*k:ℕ):ℝ)*Real.sqrt (n:ℝ) from
    mul_nonneg (mul_nonneg hR₀ (Real.log_nonneg hPN₁)) (Real.sqrt_nonneg _))
  refine h.le.trans (hRound.trans_eq ?_)
  rw [Real.sqrt_div hn₀]
  have hS : Real.sqrt (k:ℝ) ≠ 0 := (Real.sqrt_pos_of_pos hk₀).ne'
  have hSq : Real.sqrt (k:ℝ)*Real.sqrt (k:ℝ) = k := by
    simpa only [pow_two] using Real.sq_sqrt hk₀.le
  have hCancel : Real.sqrt (n:ℝ)/Real.sqrt (k:ℝ)*(k:ℝ) = Real.sqrt (n:ℝ)*Real.sqrt (k:ℝ) := by
    calc
      _ = Real.sqrt (n:ℝ)/Real.sqrt (k:ℝ)*(Real.sqrt (k:ℝ)*Real.sqrt (k:ℝ)) :=
        congrArg _ hSq.symm
      _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hS]
  rw [mul_assoc R (Real.sqrt (n:ℝ)/Real.sqrt (k:ℝ)),hCancel,← mul_assoc]

end
end AggarwalHuang
