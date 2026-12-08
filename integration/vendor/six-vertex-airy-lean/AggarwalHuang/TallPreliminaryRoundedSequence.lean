import AggarwalHuang.TallPreliminaryRoundedAspect

/-!
# The finite induction with its actual rounded aspect ratios
-/

namespace AggarwalHuang

open Finset Filter
open scoped Topology

noncomputable section

def tallPreliminaryAspectSequence (k : ℕ) (L α β : ℝ) : ℕ → ℝ
  | 0 => L
  | j+1 => tallPreliminaryNextAspect k (tallPreliminaryAspectSequence k L α β j)
      (tallPreliminaryRankStep α β j)

theorem exists_tallPreliminary_stop_with_margin {α β : ℝ}
    (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    ∃ M : ℕ, M ≤ 258 ∧ 2*β-9/10 ≤ tallPreliminaryExponentAt α M ∧
      tallPreliminaryExponentAt α M ≤ 2*β-7/8-1/250 ∧
      ∀ j < M, 2*β-7/8-1/250 < tallPreliminaryExponentAt α j := by
  have hExists : ∃ m : ℕ, tallPreliminaryExponentAt α m ≤ 2*β-7/8-1/250 := by
    refine ⟨258,?_⟩
    unfold tallPreliminaryExponentAt
    norm_num
    linarith only [hβ,hMax]
  let M := Nat.find hExists
  have hM := Nat.find_spec hExists
  have hBefore (j : ℕ) (hj : j < M) : 2*β-7/8-1/250 < tallPreliminaryExponentAt α j :=
    lt_of_not_ge (Nat.find_min hExists hj)
  refine ⟨M,Nat.find_min' hExists (show tallPreliminaryExponentAt α 258 ≤ 2*β-7/8-1/250 by
    unfold tallPreliminaryExponentAt; norm_num; linarith only [hβ,hMax]),?_,hM,hBefore⟩
  by_cases h0 : M=0
  · simpa only [h0,tallPreliminaryExponentAt,Nat.cast_zero,zero_div,sub_zero] using hα
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h := hBefore j (by rw [hj]; exact Nat.lt_succ_self j)
    unfold tallPreliminaryExponentAt at h ⊢
    rw [hj,Nat.cast_succ]
    linarith only [h]

theorem tallPreliminaryRankProduct_universal_lower258 {α β : ℝ} {M : ℕ} (hM : M ≤ 258) :
    (2:ℝ)^(-(250:ℤ)) ≤ tallPreliminaryRankProduct α β M := by
  have hP : (3/4:ℝ)^258 ≤ (3/4:ℝ)^M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
  have hHalf : (1/2:ℝ)^250 ≤ (1/2:ℝ)^129 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have hPairs : (1/2:ℝ)^129 ≤ (3/4:ℝ)^258 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)≤(3/4:ℝ)^2) 129
    simpa only [← pow_mul,show 2*129=258 by norm_num] using h
  have hNum : (2:ℝ)^(-(250:ℤ))=(1/2:ℝ)^(250:ℕ) := by
    simp only [zpow_neg,one_div,inv_pow]
    rfl
  rw [hNum]
  exact hHalf.trans (hPairs.trans (hP.trans (tallPreliminaryRankProduct_lower α β M)))

theorem tallPreliminaryAspectSequence_bounds {k M : ℕ} (hk : 0 < k) {L α β : ℝ}
    (hL : 1 ≤ L) (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M) :
    ∀ j ≤ M,
      1 ≤ tallPreliminaryAspectSequence k L α β j ∧
      L^(tallPreliminaryRankProduct α β j) ≤ tallPreliminaryAspectSequence k L α β j ∧
      tallPreliminaryAspectSequence k L α β j ≤ (2:ℝ)^j*L^(tallPreliminaryRankProduct α β j) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hD (j : ℕ) (hj : j ≤ M) :
      3/4 ≤ tallPreliminaryRankStep α β j ∧ tallPreliminaryRankStep α β j ≤ 1 := by
    have hBefore : tallPreliminaryExponentAt α M ≤ tallPreliminaryExponentAt α j := by
      unfold tallPreliminaryExponentAt
      have hCast : (j:ℝ) ≤ M := by exact_mod_cast hj
      linarith only [hCast]
    have hh := tallPreliminaryScaleExponent_bounds (hTerminal.trans hBefore)
    exact ⟨hh.1,hh.2.trans (by norm_num)⟩
  intro j hj
  induction j with
  | zero => simp only [tallPreliminaryAspectSequence,tallPreliminaryRankProduct_zero,Real.rpow_one,
      pow_zero,one_mul]; exact ⟨hL,le_rfl,le_rfl⟩
  | succ j ih =>
    have hjM : j ≤ M := (Nat.le_succ j).trans hj
    obtain ⟨hOne,hLow,hUp⟩ := ih hjM
    have hd := hD j hjM
    have hd₀ : 0 ≤ tallPreliminaryRankStep α β j := (by norm_num : (0:ℝ)≤3/4).trans hd.1
    have hBounds := tallPreliminaryNextAspect_bounds hk hOne hd₀
    have hProd : (L^(tallPreliminaryRankProduct α β j))^(tallPreliminaryRankStep α β j) =
        L^(tallPreliminaryRankProduct α β (j+1)) := by
      rw [← Real.rpow_mul hLp.le,tallPreliminaryRankProduct_succ]
    have hTwo : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hTwoPow : ((2:ℝ)^j)^(tallPreliminaryRankStep α β j) ≤ (2:ℝ)^j := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hTwo hd.2
    refine ⟨(Real.one_le_rpow hOne hd₀).trans hBounds.1,?_,?_⟩
    · rw [← hProd]
      exact (Real.rpow_le_rpow (Real.rpow_nonneg hLp.le _) hLow hd₀).trans hBounds.1
    · calc
        _ ≤ 2*(tallPreliminaryAspectSequence k L α β j)^(tallPreliminaryRankStep α β j) := hBounds.2
        _ ≤ 2*((2:ℝ)^j*L^(tallPreliminaryRankProduct α β j))^(tallPreliminaryRankStep α β j) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hOne) hUp hd₀) (by norm_num)
        _ = 2*(((2:ℝ)^j)^(tallPreliminaryRankStep α β j)*L^(tallPreliminaryRankProduct α β (j+1))) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLp.le _),hProd]
        _ ≤ 2*((2:ℝ)^j*L^(tallPreliminaryRankProduct α β (j+1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTwoPow (Real.rpow_nonneg hLp.le _))
            (by norm_num)
        _ = _ := by rw [pow_succ]; ring

/-- Every intermediate rounded aspect is bounded below by the universal
power needed to make all finitely many local estimates simultaneous. -/
theorem tallPreliminaryAspectSequence_universal_lower {k M : ℕ} (hk : 0 < k) {L α β : ℝ}
    (hL : 1 ≤ L) (hM : M ≤ 258) (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M) :
    ∀ j ≤ M, L^((2:ℝ)^(-(250:ℤ))) ≤ tallPreliminaryAspectSequence k L α β j := by
  intro j hj
  exact (Real.rpow_le_rpow_of_exponent_le hL (tallPreliminaryRankProduct_universal_lower258
    (hj.trans hM))).trans (tallPreliminaryAspectSequence_bounds hk hL hTerminal j hj).2.1

end
end AggarwalHuang
