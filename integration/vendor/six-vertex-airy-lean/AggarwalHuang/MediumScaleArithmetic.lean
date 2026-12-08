import AggarwalHuang.MediumIntervalEstimate
import AggarwalHuang.RecenteringOnScaleEstimates

/-!
# Rank and time covers in Proposition 6.3

For fixed B the lower integer endpoint of the rank range needs a
large-rank cutoff before the TOP tolerance comparison. An integer
time mesh is enough to cover the central interval and incurs only a
polynomial factor in the tail bound.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

private theorem onScaleTime_nonneg' (n : ℕ) : 0 ≤ onScaleTime n :=
  Real.rpow_nonneg (by positivity) _

theorem one_le_onScaleTime {n : ℕ} (hn : 0 < n) : 1 ≤ onScaleTime n := by
  refine (pow_le_pow_iff_left₀ zero_le_one (onScaleTime_nonneg' n) (by decide : 3 ≠ 0)).mp ?_
  rw [one_pow,onScaleTime_cube]
  exact_mod_cast hn

theorem onScaleTime_le_natCast (n : ℕ) : onScaleTime n ≤ n := by
  by_cases hn : n = 0
  · simp [hn, onScaleTime]
  · refine (pow_le_pow_iff_left₀ (onScaleTime_nonneg' n) (Nat.cast_nonneg n) (by decide : 3 ≠ 0)).mp ?_
    rw [onScaleTime_cube]
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h₂ := mul_nonneg (sub_nonneg.mpr hn₁) (Nat.cast_nonneg (α := ℝ) n)
    have h₃ := mul_nonneg (sub_nonneg.mpr hn₁) (sq_nonneg (n : ℝ))
    nlinarith only [h₂,h₃]

theorem onScaleTime_le_factor {B : ℝ} (hB : 1 ≤ B) {j n : ℕ} (hj : (j:ℝ) ≤ B*n) :
    onScaleTime j ≤ B*onScaleTime n := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  apply (pow_le_pow_iff_left₀ (onScaleTime_nonneg' j)
    (mul_nonneg hB₀ (onScaleTime_nonneg' n)) (by decide : 3 ≠ 0)).mp
  rw [mul_pow, onScaleTime_cube, onScaleTime_cube]
  refine hj.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
  nlinarith only [mul_nonneg (sub_nonneg.mpr hB) hB₀,
    mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg B)]

theorem eventually_mediumScale_rank_comparisons {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, ⌊(n:ℝ)/B⌋₊ ≤ j →
      onScaleTime n^2/B ≤ onScaleTime j^2 ∧ Real.log (n:ℝ)/2 ≤ Real.log (j:ℝ) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hγ₁ : 1 ≤ Real.sqrt B := by simpa using Real.sqrt_le_sqrt hB
  have hbSq : Real.sqrt B^2 = B := Real.sq_sqrt hB₀.le
  have hScale : ∀ᶠ n : ℕ in atTop, B ≠ 1 → (n:ℝ) ≤ ((n:ℝ)-B)*Real.sqrt B := by
    by_cases he : B = 1
    · exact Eventually.of_forall fun n h => (h he).elim
    · have hγ : 1 < Real.sqrt B := lt_of_le_of_ne hγ₁ (by
        intro h
        apply he
        rw [← hbSq, ← h, one_pow])
      filter_upwards [hN.eventually_ge_atTop (B*Real.sqrt B/(Real.sqrt B-1))] with n hn hne
      have h := (div_le_iff₀ (sub_pos.mpr hγ)).mp hn
      linarith only [h]
  filter_upwards [hN.eventually_ge_atTop ((2*B)^2), hScale] with n hn hnScale j hj
  have hjReal : (n:ℝ) - B ≤ (j:ℝ)*B := by
    have h := (Nat.lt_floor_add_one ((n:ℝ)/B)).le.trans
      (add_le_add_left (Nat.cast_le.mpr hj) 1)
    have h' := (div_le_iff₀ hB₀).mp h
    linarith only [h']
  have hSqrt : 2*B ≤ Real.sqrt (n:ℝ) := (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr hn
  have hSqrtN : 1 ≤ Real.sqrt (n:ℝ) := (by linarith only [hB] : (1:ℝ) ≤ 2*B).trans hSqrt
  have hSqrtJ : Real.sqrt (n:ℝ) ≤ j := by
    have hSq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hP := mul_le_mul_of_nonneg_right hSqrt (Real.sqrt_nonneg (n:ℝ))
    have hQ := mul_le_mul_of_nonneg_right hSqrtN hB₀.le
    have hR : Real.sqrt (n:ℝ) * B ≤ (j:ℝ)*B := by
      rw [pow_two] at hSq
      nlinarith only [hSq,hP,hQ,hjReal]
    exact le_of_mul_le_mul_right hR hB₀
  refine ⟨?_, ?_⟩
  · by_cases he : B = 1
    · subst B
      rw [div_one, Nat.floor_natCast] at hj
      rw [div_one]
      have hmono := onScaleTime_le_factor (B := (1:ℝ)) (n := j) (j := n)
        le_rfl (by simpa only [one_mul] using (Nat.cast_le.mpr hj : (n:ℝ) ≤ j))
      rw [one_mul] at hmono
      exact pow_le_pow_left₀ (onScaleTime_nonneg' n) hmono 2
    · have h₁ : onScaleTime n ≤ Real.sqrt B*onScaleTime j := by
        apply (pow_le_pow_iff_left₀ (onScaleTime_nonneg' n)
          (mul_nonneg (Real.sqrt_nonneg _) (onScaleTime_nonneg' j)) (by decide : 3 ≠ 0)).mp
        rw [mul_pow,onScaleTime_cube,onScaleTime_cube]
        refine (hnScale he).trans ((mul_le_mul_of_nonneg_right hjReal (Real.sqrt_nonneg _)).trans_eq ?_)
        rw [pow_succ' _ 2, hbSq]
        ring
      have h₂ := pow_le_pow_left₀ (onScaleTime_nonneg' n) h₁ 2
      rw [mul_pow, hbSq] at h₂
      exact (div_le_iff₀ hB₀).mpr (h₂.trans_eq (mul_comm _ _))
  · rw [← Real.log_sqrt (Nat.cast_nonneg (α := ℝ) n)]
    exact Real.log_le_log (zero_lt_one.trans_le hSqrtN) hSqrtJ

end

end AggarwalHuang
