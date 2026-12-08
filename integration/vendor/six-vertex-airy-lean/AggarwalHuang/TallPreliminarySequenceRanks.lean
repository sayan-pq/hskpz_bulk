import AggarwalHuang.TallPreliminaryRoundedSequence

/-!
# Integer ranks and source identities in the finite preliminary iteration
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

def tallPreliminaryRankSequence (k n : ℕ) (L α β : ℝ) : ℕ → ℕ
  | 0 => n
  | j+1 => tallPreliminaryNextRank k (tallPreliminaryAspectSequence k L α β j)
      (tallPreliminaryRankStep α β j)

theorem tallPreliminaryRankSequence_source_identity {k n : ℕ} (hk : 0 < k)
    {L α β : ℝ} (hInitial : (n:ℝ)=L^(3/2:ℝ)*(k:ℝ)) :
    ∀ j : ℕ, (tallPreliminaryRankSequence k n L α β j:ℝ)=
      (tallPreliminaryAspectSequence k L α β j)^(3/2:ℝ)*(k:ℝ)
  | 0 => hInitial
  | j+1 => tallPreliminaryNextAspect_rank_identity hk _ _

theorem tallPreliminaryRankProduct_antitone_before_terminal {α β : ℝ} {M : ℕ}
    (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M) :
    AntitoneOn (tallPreliminaryRankProduct α β) (Iic M) := by
  have hD (j : ℕ) (hj : j ≤ M) : tallPreliminaryRankStep α β j ≤ 1 := by
    have hCast : (j:ℝ) ≤ M := by exact_mod_cast hj
    have hBefore : tallPreliminaryExponentAt α M ≤ tallPreliminaryExponentAt α j := by
      unfold tallPreliminaryExponentAt
      linarith only [hCast]
    exact (tallPreliminaryScaleExponent_bounds (hTerminal.trans hBefore)).2.trans (by norm_num)
  have hStep (j : ℕ) (hj : j < M) :
      tallPreliminaryRankProduct α β (j+1) ≤ tallPreliminaryRankProduct α β j := by
    rw [tallPreliminaryRankProduct_succ]
    exact mul_le_of_le_one_right (tallPreliminaryRankProduct_pos α β j).le (hD j hj.le)
  intro i hi j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (hStep j (lt_of_lt_of_le (Nat.lt_succ_self j) hj)).trans
      (ih ((Nat.le_succ j).trans hj))

theorem tallPreliminaryRankSequence_two_le {k n M : ℕ} (hk : 0 < k)
    {L α β : ℝ} (hL : 1 ≤ L) (hInitial : (n:ℝ)=L^(3/2:ℝ)*(k:ℝ))
    (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M) {j : ℕ} (hj : j ≤ M)
    (hAspect : 2 ≤ tallPreliminaryAspectSequence k L α β j) :
    2 ≤ tallPreliminaryRankSequence k n L α β j := by
  have hOne := (tallPreliminaryAspectSequence_bounds hk hL hTerminal j hj).1
  have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hHeight : 2 ≤ (tallPreliminaryRankSequence k n L α β j:ℝ) := by
    rw [tallPreliminaryRankSequence_source_identity hk hInitial]
    apply hAspect.trans
    have hPow : tallPreliminaryAspectSequence k L α β j ≤
        (tallPreliminaryAspectSequence k L α β j)^(3/2:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (1:ℝ)≤3/2)
    exact hPow.trans (le_mul_of_one_le_right
      (Real.rpow_nonneg (zero_le_one.trans hOne) _) hK)
  exact_mod_cast hHeight

theorem tallPreliminaryRankSequence_strict_step {k n M : ℕ} (hk : 0 < k)
    {L α β : ℝ} (hInitial : (n:ℝ)=L^(3/2:ℝ)*(k:ℝ))
    (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M)
    (hLocal : ∀ j < M, ∀ (k : ℕ), 0 < k → ∀ d : ℝ, 3/4 ≤ d → d ≤ 19/20 →
      ∀ n : ℕ, (n:ℝ)=(tallPreliminaryAspectSequence k L α β j)^(3/2:ℝ)*(k:ℝ) →
        tallPreliminaryNextRank k (tallPreliminaryAspectSequence k L α β j) d < n) :
    ∀ j < M, tallPreliminaryRankSequence k n L α β (j+1) <
      tallPreliminaryRankSequence k n L α β j := by
  intro j hj
  have hCast : (j:ℝ) ≤ M := by exact_mod_cast hj.le
  have hBefore : tallPreliminaryExponentAt α M ≤ tallPreliminaryExponentAt α j := by
    unfold tallPreliminaryExponentAt
    linarith only [hCast]
  have hd := tallPreliminaryScaleExponent_bounds (hTerminal.trans hBefore)
  exact hLocal j hj k hk _ hd.1 hd.2 _ (tallPreliminaryRankSequence_source_identity hk hInitial j)

theorem tallPreliminaryAspectSequence_le_initial {k n M : ℕ} (hk : 0 < k)
    {L α β : ℝ} (hL : 1 ≤ L) (hInitial : (n:ℝ)=L^(3/2:ℝ)*(k:ℝ))
    (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M)
    (hStrict : ∀ j < M, tallPreliminaryRankSequence k n L α β (j+1) <
      tallPreliminaryRankSequence k n L α β j) :
    ∀ j ≤ M, tallPreliminaryAspectSequence k L α β j ≤ L := by
  have hCount : ∀ j ≤ M, tallPreliminaryRankSequence k n L α β j ≤ n := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hStrict j (by omega)).le.trans (ih (by omega))
  intro j hj
  have hOne := (tallPreliminaryAspectSequence_bounds hk hL hTerminal j hj).1
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hCount' : (tallPreliminaryAspectSequence k L α β j)^(3/2:ℝ) ≤ L^(3/2:ℝ) := by
    apply le_of_mul_le_mul_right _ hK
    rw [← tallPreliminaryRankSequence_source_identity hk hInitial,hInitial.symm]
    exact_mod_cast hCount j hj
  have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hOne) _) hCount'
    (by norm_num : 0 ≤ (2/3:ℝ))
  rw [← Real.rpow_mul (zero_le_one.trans hOne),← Real.rpow_mul (zero_le_one.trans hL),
    show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one,Real.rpow_one] at hPow
  exact hPow

end
end AggarwalHuang
