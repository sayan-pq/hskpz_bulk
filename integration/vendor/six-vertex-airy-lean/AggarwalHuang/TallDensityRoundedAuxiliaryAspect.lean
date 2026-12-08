import AggarwalHuang.TallDensityAuxiliaryAspect
import AggarwalHuang.TallPreliminaryRoundedAspect

/-!
# Exact integer ranks in the fixed-time density argument

The auxiliary rank is rounded upward and its aspect is then recovered
from that integer rank. The retained ranks and error remain controlled.
-/

namespace AggarwalHuang

noncomputable section

def tallDensityAuxiliaryRank (k i : ℕ) (ζ : ℝ) : ℕ :=
  tallPreliminaryNextRank k (tallDensityAuxiliaryAspect k i ζ) 1

def tallDensityRoundedAuxiliaryAspect (k i : ℕ) (ζ : ℝ) : ℝ :=
  tallPreliminaryNextAspect k (tallDensityAuxiliaryAspect k i ζ) 1

theorem tallDensityAuxiliaryAspect_one_le {k i : ℕ} (hk : 0 < k) (hi : k ≤ i)
    {ζ : ℝ} (hζ : 0 < ζ) : 1 ≤ tallDensityAuxiliaryAspect k i ζ := by
  apply Real.one_le_rpow
  · apply (le_div_iff₀ (by exact_mod_cast hk : (0:ℝ)<k)).mpr
    simpa only [one_mul] using (show (k:ℝ) ≤ i by exact_mod_cast hi)
  · positivity

theorem tallDensityRoundedAuxiliaryAspect_bounds {k i : ℕ} (hk : 0 < k) (hi : k ≤ i)
    {ζ : ℝ} (hζ : 0 < ζ) :
    tallDensityAuxiliaryAspect k i ζ ≤ tallDensityRoundedAuxiliaryAspect k i ζ ∧
    tallDensityRoundedAuxiliaryAspect k i ζ ≤ 2*tallDensityAuxiliaryAspect k i ζ := by
  simpa only [tallDensityRoundedAuxiliaryAspect,Real.rpow_one] using
    tallPreliminaryNextAspect_bounds hk (tallDensityAuxiliaryAspect_one_le hk hi hζ) (by norm_num : (0:ℝ)≤1)

theorem tallDensityRoundedAuxiliaryAspect_source_count {k i : ℕ} (hk : 0 < k) {ζ : ℝ} :
    (tallDensityRoundedAuxiliaryAspect k i ζ)^(3/2:ℝ)*(k:ℝ)=
      (tallDensityAuxiliaryRank k i ζ:ℝ) := by
  exact (tallPreliminaryNextAspect_rank_identity hk _ _).symm

theorem tallDensityRoundedAuxiliaryAspect_retained_count {k i : ℕ} (hk : 0 < k) (hi : k ≤ i)
    {ζ : ℝ} (hζ : 0 < ζ) :
    i ≤ ⌈((tallDensityRoundedAuxiliaryAspect k i ζ)^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊ := by
  have hL := tallDensityAuxiliaryAspect_one_le hk hi hζ
  have hPow := Real.rpow_le_rpow (zero_le_one.trans hL)
    (tallDensityRoundedAuxiliaryAspect_bounds hk hi hζ).1 (show 0 ≤ 3*ζ/2 by positivity)
  have h := mul_le_mul_of_nonneg_right hPow (Nat.cast_nonneg k : (0:ℝ)≤k)
  rw [tallDensityAuxiliaryAspect_retained_count hk hζ] at h
  apply (Nat.cast_le (α := ℝ)).mp
  refine h.trans ?_
  rw [← Real.rpow_mul (show 0 ≤ tallDensityRoundedAuxiliaryAspect k i ζ from
    (zero_le_one.trans hL).trans (tallDensityRoundedAuxiliaryAspect_bounds hk hi hζ).1),
    show ζ*(3/2:ℝ)=3*ζ/2 by ring]
  exact Nat.le_ceil _

theorem tallDensityAuxiliaryRank_gt_retained {k i : ℕ} (hk : 0 < k) (hi : k < i)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ < 1) : i < tallDensityAuxiliaryRank k i ζ := by
  have h := tallDensityAuxiliaryAspect_full_count_gt hk hi hζ hζ₁
  apply (Nat.cast_lt (α := ℝ)).mp
  exact h.trans_le (by
    change (tallDensityAuxiliaryAspect k i ζ)^(3/2:ℝ)*(k:ℝ) ≤
      (tallPreliminaryNextRank k (tallDensityAuxiliaryAspect k i ζ) 1:ℝ)
    rw [tallPreliminaryNextRank,Real.rpow_one]
    exact Nat.le_ceil _)

theorem tallDensityAuxiliaryRank_le_source {k i n : ℕ} (hk : 0 < k)
    {ζ V : ℝ} (hζ : 0 < ζ) (hV : 1 ≤ V)
    (hCount : (n:ℝ)=V^(3/2:ℝ)*(k:ℝ))
    (hi : (i:ℝ) ≤ V^(3*ζ/2:ℝ)*(k:ℝ)) : tallDensityAuxiliaryRank k i ζ ≤ n := by
  have hAux := tallDensityAuxiliaryAspect_le hk hζ hV hi
  unfold tallDensityAuxiliaryRank tallPreliminaryNextRank
  rw [Real.rpow_one]
  apply Nat.ceil_le.mpr
  rw [hCount]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ (i:ℝ)/(k:ℝ)) _) hAux (by norm_num))
    (Nat.cast_nonneg _)

theorem tallDensityRoundedAuxiliaryAspect_le_source {k i n : ℕ} (hk : 0 < k)
    {ζ V : ℝ} (hζ : 0 < ζ) (hV : 1 ≤ V)
    (hCount : (n:ℝ)=V^(3/2:ℝ)*(k:ℝ))
    (hi : (i:ℝ) ≤ V^(3*ζ/2:ℝ)*(k:ℝ)) : tallDensityRoundedAuxiliaryAspect k i ζ ≤ V := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hRank : (tallDensityAuxiliaryRank k i ζ:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast tallDensityAuxiliaryRank_le_source hk hζ hV hCount hi
  have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ (tallDensityAuxiliaryRank k i ζ:ℝ)/(k:ℝ))
    (div_le_div_of_nonneg_right hRank hK.le) (by norm_num : (0:ℝ)≤2/3)
  rw [hCount,mul_div_cancel_right₀ _ hK.ne',← Real.rpow_mul (zero_le_one.trans hV),
    show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one] at hPow
  exact hPow

theorem tallDensityRoundedAuxiliaryAspect_lower {k i : ℕ} (hk : 0 < k) (hki : k ≤ i)
    {ζ L S : ℝ} (hζ : 0 < ζ) (hL : 1 ≤ L)
    (hi : L^(6*S*tallRectangleChi:ℝ)*(k:ℝ) ≤ (i:ℝ)) :
    L^(4*S*tallRectangleChi/ζ:ℝ) ≤ tallDensityRoundedAuxiliaryAspect k i ζ :=
  (tallDensityAuxiliaryAspect_lower hk hζ hL hi).trans
    (tallDensityRoundedAuxiliaryAspect_bounds hk hki hζ).1

private theorem rounded_positive_power_upper {a b e : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (hab : a ≤ 2*b) (he : e ≤ 1) : a^e ≤ 2*b^e := by
  by_cases hE : 0 ≤ e
  · have h := Real.rpow_le_rpow (hb.trans_le hba).le hab hE
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hb.le] at h
    have hTwo : (2:ℝ)^e ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he
    exact h.trans (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hb.le _))
  · have h := Real.rpow_le_rpow_of_nonpos hb hba (le_of_not_ge hE)
    exact h.trans (by nlinarith only [Real.rpow_nonneg hb.le e])

theorem tallDensityRoundedAuxiliaryAspect_error {k i : ℕ} (hk : 0 < k) (hi : k ≤ i)
    {ζ β : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hβ : β ≤ 1) :
    ((tallDensityRoundedAuxiliaryAspect k i ζ)^ζ)^β ≤
      2*((i:ℝ)/(k:ℝ))^(2*β/3:ℝ) := by
  have hL := tallDensityAuxiliaryAspect_one_le hk hi hζ
  have hBounds := tallDensityRoundedAuxiliaryAspect_bounds hk hi hζ
  have hE : ζ*β ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hβ hζ.le
    have h' : ζ*β ≤ ζ := by simpa only [mul_one] using h
    exact h'.trans hζ₁
  have h := rounded_positive_power_upper (zero_lt_one.trans_le hL) hBounds.1 hBounds.2 hE
  rw [← Real.rpow_mul ((zero_le_one.trans hL).trans hBounds.1)]
  refine h.trans_eq ?_
  unfold tallDensityAuxiliaryAspect
  rw [← Real.rpow_mul (by positivity : 0 ≤ (i:ℝ)/(k:ℝ))]
  congr 2
  field_simp
  <;> ring

end
end AggarwalHuang
