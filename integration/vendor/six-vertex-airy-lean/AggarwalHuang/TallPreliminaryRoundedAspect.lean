import AggarwalHuang.TallPreliminaryRankRounding
import AggarwalHuang.TallPreliminaryStepBudget

/-!
# The actual aspect ratio after rounding the next rank
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

def tallPreliminaryNextAspect (k : ℕ) (L d : ℝ) : ℝ :=
  ((tallPreliminaryNextRank k L d:ℝ)/(k:ℝ))^(2/3:ℝ)

theorem tallPreliminaryNextAspect_bounds {k : ℕ} (hk : 0 < k) {L d : ℝ}
    (hL : 1 ≤ L) (hd : 0 ≤ d) :
    L^d ≤ tallPreliminaryNextAspect k L d ∧ tallPreliminaryNextAspect k L d ≤ 2*L^d := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hL₀ := zero_le_one.trans hL
  have hLower : (L^d)^(3/2:ℝ) ≤ (tallPreliminaryNextRank k L d:ℝ)/(k:ℝ) :=
    (le_div_iff₀ hK).mpr tallPreliminaryNextRank_lower
  have hUpper : (tallPreliminaryNextRank k L d:ℝ)/(k:ℝ) ≤ 2*(L^d)^(3/2:ℝ) :=
    (div_le_iff₀ hK).mpr (tallPreliminaryNextRank_upper hk hL hd)
  have hPowLower := Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg hL₀ _) _) hLower
    (by norm_num : 0 ≤ (2/3:ℝ))
  have hPowUpper := Real.rpow_le_rpow (by positivity : 0 ≤ (tallPreliminaryNextRank k L d:ℝ)/(k:ℝ))
    hUpper (by norm_num : 0 ≤ (2/3:ℝ))
  have hBase : ((L^d)^(3/2:ℝ))^(2/3:ℝ)=L^d := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hL₀ _),show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one]
  have hTwo : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤2) (by norm_num : (2/3:ℝ)≤1)
  rw [hBase] at hPowLower
  refine ⟨hPowLower,?_⟩
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg (Real.rpow_nonneg hL₀ _) _),
    hBase] at hPowUpper
  exact hPowUpper.trans (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hL₀ _))

theorem tallPreliminaryNextAspect_rank_identity {k : ℕ} (hk : 0 < k) (L d : ℝ) :
    (tallPreliminaryNextRank k L d:ℝ) =
      (tallPreliminaryNextAspect k L d)^(3/2:ℝ)*(k:ℝ) := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [tallPreliminaryNextAspect,← Real.rpow_mul (by positivity :
    0 ≤ (tallPreliminaryNextRank k L d:ℝ)/(k:ℝ)),show (2/3:ℝ)*(3/2)=1 by norm_num,
    Real.rpow_one,div_mul_cancel₀ _ hK.ne']

private theorem rounded_aspect_power_lower {b a e : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (hab : a ≤ 2*b) (he : -1 ≤ e) :
    b^e/2 ≤ a^e := by
  by_cases hE : 0 ≤ e
  · exact (div_le_self (Real.rpow_nonneg hb.le e) (by norm_num)).trans
      (Real.rpow_le_rpow hb.le hba hE)
  · have hAnti := Real.rpow_le_rpow_of_nonpos (hb.trans_le hba) hab (le_of_not_ge hE)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hb.le] at hAnti
    have hFactor : (1/2:ℝ) ≤ (2:ℝ)^e := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he
      simpa only [Real.rpow_neg_one,one_div] using h
    have hFirst : b^e/2 ≤ (2:ℝ)^e*b^e := by
      nlinarith only [mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg hb.le e)]
    exact hFirst.trans hAnti

theorem tallPreliminaryNextAspect_power_lower {k : ℕ} (hk : 0 < k) {L d e : ℝ}
    (hL : 1 ≤ L) (hd : 0 ≤ d) (he : -1 ≤ e) :
    (L^d)^e/2 ≤ (tallPreliminaryNextAspect k L d)^e := by
  have hBounds := tallPreliminaryNextAspect_bounds hk hL hd
  exact rounded_aspect_power_lower (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) hBounds.1 hBounds.2 he

/-- The available exponent slack absorbs the ceiling before the next
application, even when the new error exponent is negative. -/
theorem eventually_tallPreliminary_error_le_roundedAspect
    {B R α β : ℝ} (hB : 0 < B) (hβ : 3/8 ≤ β)
    (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, 0 < k →
      let θ := tallPreliminaryContraction B L α
      let d := tallPreliminaryScaleExponent α β
      2*((8*R^2+B)*tallPreliminaryTimeError L β θ)+2*θ*B*(1+2*L^d) ≤
        (tallPreliminaryNextAspect k L d)^(α-1/250) := by
  let δ : ℝ := (1/225:ℝ)-1/250
  have hδ : 0 < δ := by dsimp only [δ]; norm_num
  filter_upwards [tallPreliminary_step_error_absorbed_with_rank_factor_and_decrement
    (R := R) 2 (1/225) (by norm_num) hB hα hMax,
    (tendsto_rpow_atTop (mul_pos (by norm_num : (0:ℝ)<3/4) hδ)).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hBudget hPower hL
  intro k hk θ d
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hd := tallPreliminaryScaleExponent_bounds hα
  have hd₀ : 0 ≤ d := (by norm_num : (0:ℝ)≤3/4).trans hd.1
  have hb : 0 < L^d := Real.rpow_pos_of_pos hLp _
  have hA := tallPreliminaryNextAspect_bounds hk hL hd₀
  have he : -1 ≤ α-1/250 := by linarith only [hα,hβ]
  have hPow : 2 ≤ (L^d)^δ := by
    rw [← Real.rpow_mul hLp.le]
    exact hPower.trans (Real.rpow_le_rpow_of_exponent_le hL
      (mul_le_mul_of_nonneg_right hd.1 hδ.le))
  have hEq : (L^d)^(α-1/225)*(L^d)^δ=(L^d)^(α-1/250) := by
    rw [← Real.rpow_add hb]
    congr 1
    dsimp only [δ]
    ring
  have hHalf : (L^d)^(α-1/225) ≤ (L^d)^(α-1/250)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [← hEq]
    exact mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hb.le _)
  exact hBudget.trans (hHalf.trans (rounded_aspect_power_lower hb hA.1 hA.2 he))

end
end AggarwalHuang
