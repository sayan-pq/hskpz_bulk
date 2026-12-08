import AggarwalHuang.TallPreliminarySequenceRanks

/-!
# The terminal error and retained rank after finitely many rounded steps
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

set_option exponentiation.threshold 64 in
set_option maxRecDepth 2000 in
theorem eventually_tallPreliminary_terminal_error {M : ℕ} (hM : M ≤ 258)
    {α β : ℝ} (hMax : α ≤ 9/10)
    (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M)
    (hMargin : tallPreliminaryExponentAt α M ≤ 2*β-7/8-1/250) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, 0 < k →
      (tallPreliminaryAspectSequence k L α β M)^(tallPreliminaryExponentAt α M) ≤
        (L^(tallPreliminaryRankProduct α β M))^(2*β-7/8) := by
  let ζ₀ : ℝ := (2:ℝ)^(-(250:ℤ))
  have hPower (n : ℤ) : 0 < (2:ℝ)^n := zpow_pos zero_lt_two n
  have hζ₀ := hPower (-(250:ℤ))
  filter_upwards [(tendsto_rpow_atTop (div_pos hζ₀ (by norm_num : (0:ℝ)<250))).eventually_ge_atTop
      ((2:ℝ)^(258:ℕ)),eventually_ge_atTop (1:ℝ)] with L hLarge hL
  intro k hk
  let ζ := tallPreliminaryRankProduct α β M
  let a := tallPreliminaryExponentAt α M
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hζ : 0 < ζ := tallPreliminaryRankProduct_pos α β M
  have hζLow : ζ₀ ≤ ζ := tallPreliminaryRankProduct_universal_lower258 hM
  have hBounds := tallPreliminaryAspectSequence_bounds hk hL hTerminal M le_rfl
  have hb : 0 < L^ζ := Real.rpow_pos_of_pos hLp _
  have hA : a ≤ 1 := by
    have hNat : (0:ℝ) ≤ M := Nat.cast_nonneg _
    dsimp only [a,tallPreliminaryExponentAt]
    linarith only [hMax,hNat]
  by_cases ha : a ≤ 0
  · have hAnti := Real.rpow_le_rpow_of_nonpos hb hBounds.2.1 ha
    exact hAnti.trans (Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hL hζ.le)
      (by dsimp only [a]; linarith only [hMargin]))
  · have ha₀ : 0 ≤ a := le_of_not_ge ha
    have hUp := Real.rpow_le_rpow (zero_le_one.trans hBounds.1) hBounds.2.2 ha₀
    rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^M) (Real.rpow_nonneg hLp.le _)] at hUp
    have hTwo : ((2:ℝ)^M)^a ≤ (2:ℝ)^M := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hA
    have hGap : ζ₀/250 ≤ ζ*((2*β-7/8)-a) := by
      have hD : (1/250:ℝ) ≤ (2*β-7/8)-a := by dsimp only [a]; linarith only [hMargin]
      exact (div_le_div_of_nonneg_right hζLow (by norm_num)).trans
        (by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hD hζ.le)
    have hPower : (2:ℝ)^M ≤ L^(ζ*((2*β-7/8)-a)) := calc
      _ ≤ (2:ℝ)^(258:ℕ) := pow_le_pow_right₀ (by norm_num) hM
      _ ≤ L^(ζ₀/250) := hLarge
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL hGap
    calc
      _ ≤ (2:ℝ)^M*(L^ζ)^a := hUp.trans (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hb.le _))
      _ ≤ L^(ζ*((2*β-7/8)-a))*(L^ζ)^a :=
        mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hb.le _)
      _ = (L^ζ)^(2*β-7/8) := by
        rw [← Real.rpow_mul hLp.le,← Real.rpow_add hLp,← Real.rpow_mul hLp.le]
        congr 1
        ring

theorem tallPreliminary_terminal_rank {k n M : ℕ} (hk : 0 < k)
    {L α β : ℝ} (hL : 1 ≤ L) (hInitial : (n:ℝ)=L^(3/2:ℝ)*(k:ℝ))
    (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M) :
    ⌈(L^(tallPreliminaryRankProduct α β M))^(3/2:ℝ)*(k:ℝ)⌉₊ ≤
      tallPreliminaryRankSequence k n L α β M := by
  apply Nat.ceil_le.mpr
  rw [tallPreliminaryRankSequence_source_identity hk hInitial]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _)
      (tallPreliminaryAspectSequence_bounds hk hL hTerminal M le_rfl).2.1 (by norm_num))
    (Nat.cast_nonneg _)

end
end AggarwalHuang
