import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The actual observation order leaves a decaying Gaussian after the close-cap quotient -/
namespace AggarwalHuang
noncomputable section
set_option maxHeartbeats 1600000

theorem ordered_left_gaussian_quotient_exponent_le
    {t a b L u v : ℝ} (ht : 0 < t) (hab : b ≤ a) (hL : 0 ≤ L)
    (ha : 2*|a| ≤ L) (hb : 2*|b| ≤ L) (hu : u ≤ -L) (hv : v ≤ -L) :
    (min u v-b)^2/(2*t)+(1-(u-b)^2)/(2*t)+(1-(v-a)^2)/(2*t) ≤
      1/t-L^2/(8*t) := by
  have hSquare (w E : ℝ) (hw : w ≤ -L) (hE : 2*|E| ≤ L) : L^2/4 ≤ (w-E)^2 := by
    have hGap : L/2 ≤ E-w := by linarith only [hw,hE,neg_le_abs E]
    have h := pow_le_pow_left₀ (div_nonneg hL (by norm_num : (0:ℝ)≤2)) hGap 2
    nlinarith only [h]
  have hNumerator : (min u v-b)^2+1-(u-b)^2+1-(v-a)^2 ≤ 2-L^2/4 := by
    by_cases hUV : u ≤ v
    · rw [min_eq_left hUV]
      nlinarith only [hSquare v a hv ha]
    · rw [min_eq_right (lt_of_not_ge hUV).le]
      have hSide : 2*v-a-b ≤ 0 := by
        linarith only [hv,ha,hb,neg_le_abs a,neg_le_abs b,hL]
      have hProduct := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hSide
      nlinarith only [hProduct,hSquare u b hu hb]
  calc
    _ = ((min u v-b)^2+1-(u-b)^2+1-(v-a)^2)/(2*t) := by ring
    _ ≤ (2-L^2/4)/(2*t) := div_le_div_of_nonneg_right hNumerator (by positivity)
    _ = _ := by ring

end
end AggarwalHuang
