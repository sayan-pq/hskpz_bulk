import AggarwalHuang.DyadicShellFiniteIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# An explicit logarithmic horizon for dyadic shells
-/

namespace AggarwalHuang

noncomputable section

def dyadicShellLogHorizon (δ K : ℝ) : ℕ := ⌈Real.log (K/δ)/Real.log 2⌉₊+1

theorem dyadicShellLogHorizon_bounds {δ K : ℝ} (hδ : 0 < δ) (hδK : δ ≤ K) :
    K < δ*2^(dyadicShellLogHorizon δ K) ∧
      (dyadicShellLogHorizon δ K:ℝ) ≤ 2+Real.log (K/δ)/Real.log 2 := by
  let s := Real.log (K/δ)/Real.log 2
  have hK : 0 < K := hδ.trans_le hδK
  have hRatio : 0 < K/δ := div_pos hK hδ
  have hRatio1 : 1 ≤ K/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hδK)
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg hRatio1) hLog2.le
  have hCeil : s ≤ (⌈s⌉₊:ℝ) := Nat.le_ceil s
  have hCeilUpper : (⌈s⌉₊:ℝ) < s+1 := Nat.ceil_lt_add_one hs
  have hHorizon : s < (dyadicShellLogHorizon δ K:ℝ) := by
    change s < ((⌈s⌉₊+1:ℕ):ℝ)
    push_cast
    linarith only [hCeil]
  have hExponent := mul_lt_mul_of_pos_right hHorizon hLog2
  have hEq : s*Real.log 2=Real.log (K/δ) := by dsimp only [s];field_simp [hLog2.ne']
  rw [hEq] at hExponent
  have hPower : Real.log (K/δ) < Real.log ((2:ℝ)^dyadicShellLogHorizon δ K) := by
    rw [Real.log_pow]
    exact hExponent
  have hBound : K/δ < (2:ℝ)^dyadicShellLogHorizon δ K :=
    (Real.log_lt_log_iff hRatio (by positivity)).mp hPower
  constructor
  · have h := (div_lt_iff₀ hδ).mp hBound
    simpa only [mul_comm] using h
  · change ((⌈s⌉₊+1:ℕ):ℝ) ≤ 2+s
    push_cast
    linarith only [hCeilUpper]

end
end AggarwalHuang
