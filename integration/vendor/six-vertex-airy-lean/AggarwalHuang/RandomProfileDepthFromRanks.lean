import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import AggarwalHuang.BridgeQuantileLogPadding

/-!
# Transferring coarse path positions to the random profile depths

This is the rank-shift algebra in (11.16). Its upper bound holds up to
the final rank. The lower bound uses the ranks before the bottom cutoff.
-/

namespace AggarwalHuang

open Filter

noncomputable section

private theorem twoThirds_add_le_add_one {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbOne : b ≤ 1) :
    (a+b)^(2/3:ℝ) ≤ a^(2/3:ℝ)+1 := by
  have h := Real.rpow_add_le_add_rpow ha hb (show (0:ℝ) ≤ 2/3 by norm_num)
    (show (2/3:ℝ) ≤ 1 by norm_num)
  have hPow : b^(2/3:ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hb hbOne (show (0:ℝ) ≤ 2/3 by norm_num)
  exact h.trans (add_le_add_right hPow _)

/-- The upper coarse position bound passes to every controlled source
quantile, including the final ranks. -/
theorem randomProfile_upper_depth_of_rank_brackets
    {n k p : ℕ} (hk : 0 < k) (hpK : p ≤ k) {B M δ : ℝ}
    (hB : 1 ≤ B) (hM : 1+2*B ≤ M) (hδ : δ ≤ 1)
    (X : Fin n → ℝ) (Γ : ℕ → ℝ)
    (hPosition : ∀ i : Fin n,X i ≤ M-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ))
    (hBracket : ∀ i : Fin n,i.val+p < n → Γ (i.val+p)-δ ≤ X i) :
    ∀ j < n,p ≤ j → Γ j ≤ 2*M-B⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := by
  intro j hj hpj
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hBP : 0 < B := zero_lt_one.trans_le hB
  have hInv : 0 ≤ B⁻¹ := inv_nonneg.mpr hBP.le
  have hInvOne : B⁻¹ ≤ 1 := (inv_le_one₀ hBP).mpr hB
  have hBudget : δ+B⁻¹ ≤ M := by linarith only [hδ,hInvOne,hM,hB]
  let i : Fin n := ⟨j-p,by omega⟩
  have hIndex : i.val+p=j := by dsimp only [i]; omega
  have hBand := hBracket i (by rw [hIndex]; exact hj)
  rw [hIndex] at hBand
  have hP : (p:ℝ)/(k:ℝ) ≤ 1 := (div_le_one hK).mpr (by exact_mod_cast hpK)
  have hSplit : ((j:ℝ)+1)/(k:ℝ)=((i.val:ℝ)+1)/(k:ℝ)+(p:ℝ)/(k:ℝ) := by
    dsimp only [i]
    rw [Nat.cast_sub hpj]
    ring
  have hPower : (((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤
      (((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)+1 := by
    rw [hSplit]
    exact twoThirds_add_le_add_one (by positivity) (by positivity) hP
  have hScaled := mul_le_mul_of_nonneg_left hPower hInv
  nlinarith only [hBand,hPosition i,hScaled,hBudget]

/-- Before the bottom rank cutoff, the lower coarse position bound
passes to the same source profile with a uniformly enlarged constant. -/
theorem randomProfile_lower_depth_of_rank_brackets
    {n k p : ℕ} (hk : 0 < k) (hpK : p ≤ k) {B M δ : ℝ}
    (hB : 1 ≤ B) (hM : 1+2*B ≤ M) (hδ : δ ≤ 1)
    (X : Fin n → ℝ) (Γ : ℕ → ℝ)
    (hPosition : ∀ i : Fin n,-M-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ X i)
    (hBracket : ∀ i : Fin n,p ≤ i.val → X i ≤ Γ (i.val-p)+δ) :
    ∀ j : ℕ,j+p < n → -2*M-2*B*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ Γ j := by
  intro j hj
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hBudget : δ+2*B ≤ M := by linarith only [hδ,hM]
  let i : Fin n := ⟨j+p,hj⟩
  have hiP : p ≤ i.val := by dsimp only [i]; omega
  have hBand := hBracket i hiP
  have hIndex : i.val-p=j := by dsimp only [i]; omega
  rw [hIndex] at hBand
  have hP : (p:ℝ)/(k:ℝ) ≤ 1 := (div_le_one hK).mpr (by exact_mod_cast hpK)
  have hSplit : ((i.val:ℝ)+1)/(k:ℝ)=((j:ℝ)+1)/(k:ℝ)+(p:ℝ)/(k:ℝ) := by
    dsimp only [i]
    rw [Nat.cast_add]
    ring
  have hPower : (((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤
      (((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)+1 := by
    rw [hSplit]
    exact twoThirds_add_le_add_one (by positivity) (by positivity) hP
  have hScaled := mul_le_mul_of_nonneg_left hPower (show 0 ≤ 2*B by linarith only [hB])
  nlinarith only [hBand,hPosition i,hScaled,hBudget]

/-- Near the bottom cutoff, the source support replaces the observed
lower bound, with a constant independent of the total number of ranks. -/
theorem randomProfile_lower_depth_at_bottom
    {n k p : ℕ} (hk : 0 < k) (hpN : 2*p ≤ n) {L S : ℝ} (hS : 0 ≤ S)
    (hAspect : ((n:ℝ)/(k:ℝ))^(2/3:ℝ)=L)
    (Γ : ℕ → ℝ) (hSupport : ∀ j < n,-S*L ≤ Γ j) :
    ∀ j < n,n ≤ j+p → -2*S*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ Γ j := by
  intro j hj hEnd
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hIndex : n ≤ 2*(j+1) := by omega
  have hIndexReal : (n:ℝ) ≤ 2*((j:ℝ)+1) := by exact_mod_cast hIndex
  have hCompare : (n:ℝ)/(k:ℝ) ≤ 2*(((j:ℝ)+1)/(k:ℝ)) := by
    have h := div_le_div_of_nonneg_right hIndexReal hK.le
    simpa only [mul_div_assoc] using h
  have hPow := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (n:ℝ)/(k:ℝ)) hCompare
    (show (0:ℝ) ≤ 2/3 by norm_num)
  rw [hAspect,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at hPow
  have hTwo : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 2 by norm_num) (show (2/3:ℝ) ≤ 1 by norm_num)
  have hLPow : L ≤ 2*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) :=
    hPow.trans (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg (by positivity) _))
  have hScaled := mul_le_mul_of_nonneg_left hLPow hS
  linarith only [hScaled,hSupport j hj]

/-- Both random-profile depth bounds follow from the coarse observed
positions, the rank brackets and the actual support lower bound. -/
theorem randomProfile_depth_of_rank_brackets
    {n k p : ℕ} (hk : 0 < k) (hpK : p ≤ k) (hpN : 2*p ≤ n)
    {B M δ L S : ℝ} (hB : 1 ≤ B) (hM : 1+2*B ≤ M) (hδ : δ ≤ 1) (hS : 0 ≤ S)
    (hAspect : ((n:ℝ)/(k:ℝ))^(2/3:ℝ)=L)
    (X : Fin n → ℝ) (Γ : ℕ → ℝ)
    (hPosition : ∀ i : Fin n,
      -M-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ X i ∧
      X i ≤ M-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ))
    (hBracket : ∀ i : Fin n,
      (i.val+p < n → Γ (i.val+p)-δ ≤ X i) ∧
      (p ≤ i.val → X i ≤ Γ (i.val-p)+δ))
    (hSupport : ∀ j < n,-S*L ≤ Γ j) :
    let P := 1+2*M+3*B+2*S
    1 ≤ P ∧ ∀ j < n,p ≤ j →
      -P*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)-P ≤ Γ j ∧
      Γ j ≤ P-P⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := by
  intro P
  have hBP : 0 < B := zero_lt_one.trans_le hB
  have hMPos : 0 ≤ M := by linarith only [hB,hM]
  have hP : 1 ≤ P := by dsimp only [P]; linarith only [hB,hM,hS]
  have hMP : 2*M ≤ P := by dsimp only [P]; linarith only [hB,hS]
  have hB2P : 2*B ≤ P := by dsimp only [P]; linarith only [hB,hMPos,hS]
  have hBPP : B ≤ P := by dsimp only [P]; linarith only [hB,hMPos,hS]
  have hSP : 2*S ≤ P := by dsimp only [P]; linarith only [hB,hMPos]
  have hUpper := randomProfile_upper_depth_of_rank_brackets hk hpK hB hM hδ X Γ
    (fun i => (hPosition i).2) (fun i => (hBracket i).1)
  have hLower := randomProfile_lower_depth_of_rank_brackets hk hpK hB hM hδ X Γ
    (fun i => (hPosition i).1) (fun i => (hBracket i).2)
  have hBottom := randomProfile_lower_depth_at_bottom hk hpN hS hAspect Γ hSupport
  refine ⟨hP,?_⟩
  intro j hj hpj
  have hDepth : 0 ≤ (((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := Real.rpow_nonneg (by positivity) _
  constructor
  · by_cases hEnd : j+p < n
    · have hMul := mul_le_mul_of_nonneg_right hB2P hDepth
      linarith only [hLower j hEnd,hMul,hMP]
    · have hMul := mul_le_mul_of_nonneg_right hSP hDepth
      linarith only [hBottom j hj (le_of_not_gt hEnd),hMul,hP]
  · have hInv : P⁻¹ ≤ B⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hP) hBP).mpr hBPP
    have hMul := mul_le_mul_of_nonneg_right hInv hDepth
    linarith only [hUpper j hj hpj,hMul,hMP]

/-- The coarse-position constant used in Section 11.2 satisfies the
budget required by the rank-shift estimates. -/
theorem one_add_two_mul_le_paper_coarseProfileM {B : ℝ} (hB : 1 ≤ B) :
    1+2*B ≤ B+9*B^3*Real.pi^2/64+1 := by
  have hBN : 0 ≤ B := zero_le_one.trans hB
  have hCube : B ≤ B^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hB (show (1:ℕ) ≤ 3 by decide)
  have hPiSq : (9:ℝ) ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_three]
  have hProduct := mul_le_mul hCube hPiSq (by norm_num : (0:ℝ) ≤ 9) (pow_nonneg hBN 3)
  nlinarith only [hProduct,hBN]

/-- The logarithmic rank shift is eventually at most half of the base
rank, uniformly for every polynomial aspect range. -/
theorem eventually_two_mul_profileRankShift_le {D : ℝ} (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop,1 ≤ k ∧ ∀ n : ℕ,k ≤ n → (n:ℝ) ≤ (k:ℝ)^D →
      2*⌊Real.log (n:ℝ)^6⌋₊ ≤ k := by
  have hGrow := eventually_mul_logPow_le_sqrt 6 (show 0 < 2*D^6 by positivity)
  filter_upwards [hGrow,eventually_ge_atTop (1:ℕ)] with k hkGrow hkOne
  refine ⟨hkOne,?_⟩
  intro n hkn hn
  have hkReal : (1:ℝ) ≤ k := by exact_mod_cast hkOne
  have hkPos : 0 < (k:ℝ) := zero_lt_one.trans_le hkReal
  have hnPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLogN : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hLog : Real.log (n:ℝ) ≤ D*Real.log (k:ℝ) := by
    simpa only [Real.log_rpow hkPos] using Real.log_le_log hnPos hn
  have hPower : Real.log (n:ℝ)^6 ≤ D^6*Real.log (k:ℝ)^6 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hLogN hLog 6
  have hFloor : (⌊Real.log (n:ℝ)^6⌋₊:ℝ) ≤ Real.log (n:ℝ)^6 := Nat.floor_le (by positivity)
  have hSqrt : Real.sqrt (k:ℝ) ≤ k := Real.sqrt_le_iff.mpr
    ⟨hkPos.le,by nlinarith only [mul_nonneg hkPos.le (sub_nonneg.mpr hkReal)]⟩
  have hResult : (2:ℝ)*(⌊Real.log (n:ℝ)^6⌋₊:ℝ) ≤ k := by
    nlinarith only [hFloor,hPower,hkGrow,hSqrt]
  exact_mod_cast hResult

end
end AggarwalHuang
