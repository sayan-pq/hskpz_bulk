import AggarwalHuang.TallPreliminaryRankIteration
import AggarwalHuang.RecenteringOnScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Keeping the ceilings in the Section 13 rank iteration
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

/-- The next integer rank in (13.20). -/
def tallPreliminaryNextRank (k : ℕ) (L d : ℝ) : ℕ :=
  ⌈(L^d)^(3/2:ℝ)*(k:ℝ)⌉₊

theorem tallPreliminaryNextRank_mono_exponent {k : ℕ} {L d e : ℝ}
    (hL : 1 ≤ L) (hde : d ≤ e) : tallPreliminaryNextRank k L d ≤ tallPreliminaryNextRank k L e := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) (Real.rpow_le_rpow_of_exponent_le hL hde)
      (by norm_num)) (Nat.cast_nonneg _)

theorem tallPreliminaryNextRank_lower {k : ℕ} {L d : ℝ} :
    (L^d)^(3/2:ℝ)*(k:ℝ) ≤ (tallPreliminaryNextRank k L d:ℝ) :=
  Nat.le_ceil _

theorem tallPreliminaryNextRank_upper {k : ℕ} (hk : 0 < k) {L d : ℝ}
    (hL : 1 ≤ L) (hd : 0 ≤ d) :
    (tallPreliminaryNextRank k L d:ℝ) ≤ 2*(L^d)^(3/2:ℝ)*(k:ℝ) := by
  have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hOne : 1 ≤ (L^d)^(3/2:ℝ)*(k:ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (Real.one_le_rpow hL hd) (by norm_num)) hK
  have h := Nat.ceil_lt_add_one (show 0 ≤ (L^d)^(3/2:ℝ)*(k:ℝ) by positivity)
  change (⌈(L^d)^(3/2:ℝ)*(k:ℝ)⌉₊:ℝ) ≤ _
  linarith only [h,hOne]

/-- The rank ceiling changes the classical depth by at most a factor two. -/
theorem tallPreliminaryNextRank_depth {k : ℕ} (hk : 0 < k) {L d : ℝ}
    (hL : 1 ≤ L) (hd : 0 ≤ d) {i : ℕ} (hi : i < tallPreliminaryNextRank k L d) :
    onScaleRankHeight i ≤ 2*L^d*onScaleTime k^2 := by
  have hL₀ := zero_le_one.trans hL
  have hK₀ : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hi' : (i:ℝ)+1 ≤ (tallPreliminaryNextRank k L d:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hi
  have hN := tallPreliminaryNextRank_upper hk hL hd
  have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ (i:ℝ)+1) (hi'.trans hN)
    (by norm_num : 0 ≤ (2/3:ℝ))
  rw [onScaleRankHeight,onScaleTime_sq]
  have hTwo : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤2) (by norm_num : (2/3:ℝ)≤1)
  have hExpand : (2*(L^d)^(3/2:ℝ)*(k:ℝ))^(2/3:ℝ) =
      (2:ℝ)^(2/3:ℝ)*L^d*(k:ℝ)^(2/3:ℝ) := by
    rw [Real.mul_rpow (by positivity : 0 ≤ 2*(L^d)^(3/2:ℝ)) hK₀,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg (Real.rpow_nonneg hL₀ _) _),
      ← Real.rpow_mul (Real.rpow_nonneg hL₀ _),show (3/2:ℝ)*(2/3)=1 by norm_num,
      Real.rpow_one]
  exact (hPow.trans_eq hExpand).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hL₀ _))
      (Real.rpow_nonneg hK₀ _))

/-- A sufficiently large aspect ratio makes every legal next rank
strictly smaller than the source rank. This retains the bottom curve
needed for the subsequent Gibbs resampling. -/
theorem eventually_tallPreliminaryNextRank_lt :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ), 0 < k → ∀ d : ℝ, 3/4 ≤ d → d ≤ 19/20 →
      ∀ n : ℕ, (n:ℝ)=L^(3/2:ℝ)*(k:ℝ) → tallPreliminaryNextRank k L d < n := by
  have hLarge := (tendsto_rpow_atTop (by norm_num : 0 < (3/40:ℝ))).eventually_ge_atTop 4
  filter_upwards [hLarge,eventually_ge_atTop (2:ℝ)] with L hPow hL
  intro k hk d hd hd' n hn
  have hLp : 0 < L := (by norm_num : (0:ℝ)<2).trans_le hL
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hD : 0 ≤ d := (by norm_num : (0:ℝ)≤3/4).trans hd
  have hQ : (L^d)^(3/2:ℝ) ≤ L^(3/2:ℝ)/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    rw [← Real.rpow_mul hLp.le]
    calc
      L^(d*(3/2:ℝ))*4 ≤ L^(d*(3/2:ℝ))*L^(3/40:ℝ) :=
        mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hLp.le _)
      _ = L^(d*(3/2:ℝ)+3/40) := (Real.rpow_add hLp _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith only [hd'])
  have hOne : 1 ≤ L^(3/2:ℝ)*(k:ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL₁ (by norm_num)) hK
  have hNext := tallPreliminaryNextRank_upper hk hL₁ hD
  have hProd := mul_le_mul_of_nonneg_right hQ (zero_le_one.trans hK)
  have hP : (tallPreliminaryNextRank k L d:ℝ) < (n:ℝ) := by
    rw [hn]
    linarith only [hNext,hProd,hOne]
  exact_mod_cast hP

end
end AggarwalHuang
