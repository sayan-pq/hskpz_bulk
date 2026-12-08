import AggarwalHuang.TallPreliminaryExponents
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Quantitative bookkeeping of the Section 13 induction

The product of the contraction exponents controls every intermediate
rank scale.
-/

namespace AggarwalHuang

open Finset

noncomputable section

def tallPreliminaryExponentAt (α : ℝ) (j : ℕ) : ℝ := α-(j:ℝ)/250

def tallPreliminaryRankStep (α β : ℝ) (j : ℕ) : ℝ :=
  tallPreliminaryScaleExponent (tallPreliminaryExponentAt α j) β

def tallPreliminaryRankProduct (α β : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ range m, tallPreliminaryRankStep α β j

theorem tallPreliminaryRankProduct_zero (α β : ℝ) :
    tallPreliminaryRankProduct α β 0=1 := by simp [tallPreliminaryRankProduct]

theorem tallPreliminaryRankProduct_succ (α β : ℝ) (m : ℕ) :
    tallPreliminaryRankProduct α β (m+1)=
      tallPreliminaryRankProduct α β m*tallPreliminaryRankStep α β m := by
  exact prod_range_succ _ _

theorem tallPreliminaryRankProduct_pos (α β : ℝ) (m : ℕ) :
    0 < tallPreliminaryRankProduct α β m := by
  apply prod_pos
  intro j _
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) (le_max_left ..)

theorem tallPreliminaryRankProduct_lower (α β : ℝ) (m : ℕ) :
    (3/4:ℝ)^m ≤ tallPreliminaryRankProduct α β m := by
  induction m with
  | zero => simp [tallPreliminaryRankProduct]
  | succ m ih =>
    rw [tallPreliminaryRankProduct_succ,pow_succ]
    exact mul_le_mul ih (le_max_left ..) (by positivity)
      (tallPreliminaryRankProduct_pos α β m).le

theorem tallPreliminaryRankProduct_antitone {α β : ℝ} {m : ℕ}
    (hStop : ∀ j < m, 2*β-7/8 < tallPreliminaryExponentAt α j) :
    AntitoneOn (tallPreliminaryRankProduct α β) (Set.Iic m) := by
  have hStep (j : ℕ) (hj : j < m) :
      tallPreliminaryRankProduct α β (j+1) ≤ tallPreliminaryRankProduct α β j := by
    have h := hStop j hj
    have hD : tallPreliminaryRankStep α β j ≤ 1 := max_le (by norm_num) (by
      unfold tallPreliminaryExponentAt at h
      unfold tallPreliminaryExponentAt
      linarith only [h])
    rw [tallPreliminaryRankProduct_succ]
    exact mul_le_of_le_one_right (tallPreliminaryRankProduct_pos α β j).le hD
  intro i hi j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (hStep j (lt_of_lt_of_le (Nat.lt_succ_self j) hj)).trans
      (ih (le_trans (Nat.le_succ j) hj))

/-- Even the maximal 257-step stopping time leaves more rank than the
paper's claimed universal (2^{-250}) factor. -/
theorem tallPreliminaryRankProduct_universal_lower {α β : ℝ} {m : ℕ} (hm : m ≤ 257) :
    (2:ℝ)^(-(250:ℤ)) ≤ tallPreliminaryRankProduct α β m := by
  have hPow : (3/4:ℝ)^257 ≤ (3/4:ℝ)^m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hNum : (2:ℝ)^(-(250:ℤ)) = (1/2:ℝ)^(250:ℕ) := by
    simp only [zpow_neg,one_div,inv_pow]
    rfl
  have hHalf : (1/2:ℝ)^250 ≤ (1/2:ℝ)^129 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have hPairs : (1/2:ℝ)^129 ≤ (3/4:ℝ)^258 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)≤(3/4:ℝ)^2) 129
    simpa only [← pow_mul,show 2*129=258 by norm_num] using h
  have hEnd : (3/4:ℝ)^258 ≤ (3/4:ℝ)^257 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  rw [hNum]
  exact hHalf.trans (hPairs.trans (hEnd.trans (hPow.trans (tallPreliminaryRankProduct_lower α β m))))

/-- The number of iterations has a linear failure budget that fits
within the probability constant stated in Proposition 12.9. -/
theorem tallPreliminary_failure_budget {m : ℕ} (hm : m ≤ 257) :
    (2:ℝ)*(m:ℝ) ≤ (3:ℝ)^250 := by
  have h : (m:ℝ) ≤ 257 := by exact_mod_cast hm
  have hPow : (3:ℝ)^6 ≤ (3:ℝ)^250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  norm_num at hPow
  linarith only [h,hPow]

end
end AggarwalHuang
