import AggarwalHuang.ClosedDysonQuantileBand

/-!
# The logarithmic rank-padding budget in Lemma 11.5

A uniform logarithmic-square bound for the true count mean error and
variance gives the paper's logarithmic-sixth rank padding, after the
finite rank union bound.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory

noncomputable section

theorem eventually_dyson_logSix_rank_failure_le (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      2*(n:ℝ)*Real.exp (C*Real.log (n:ℝ)^2-(⌊Real.log (n:ℝ)^6⌋₊:ℝ)-1/2) ≤
        Real.exp (-Real.log (n:ℝ)^2) := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),hLog.eventually_ge_atTop (max 2 (C+3))] with n hn hLogn
  let ℓ := Real.log (n:ℝ)
  have hℓ : 2 ≤ ℓ := (le_max_left _ _).trans hLogn
  have hC : C+3 ≤ ℓ := (le_max_right _ _).trans hLogn
  have hℓOne : 1 ≤ ℓ := by linarith only [hℓ]
  have hFourth : C+3 ≤ ℓ^4 := hC.trans (le_self_pow₀ hℓOne (by decide : (4:ℕ) ≠ 0))
  have hSix : (C+3)*ℓ^2 ≤ ℓ^6 := by
    calc
      _ ≤ ℓ^4*ℓ^2 := mul_le_mul_of_nonneg_right hFourth (sq_nonneg ℓ)
      _ = ℓ^6 := by ring
  have hFloor : ℓ^6-1 ≤ (⌊ℓ^6⌋₊:ℝ) := (Nat.sub_one_lt_floor (ℓ^6)).le
  have hSq : 2*ℓ ≤ ℓ^2 := by nlinarith only [hℓ]
  have hExponent : 2*ℓ+(C*ℓ^2-(⌊ℓ^6⌋₊:ℝ)-1/2) ≤ -ℓ^2 := by
    nlinarith only [hSix,hFloor,hSq,hℓ]
  have hNpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hPrefactor : 2*(n:ℝ) ≤ Real.exp (2*ℓ) := by
    rw [show 2*ℓ=ℓ+ℓ by ring,Real.exp_add,show Real.exp ℓ=(n:ℝ) by
      dsimp only [ℓ]
      exact Real.exp_log hNpos]
    exact mul_le_mul_of_nonneg_right hN hNpos.le
  change 2*(n:ℝ)*Real.exp (C*ℓ^2-(⌊ℓ^6⌋₊:ℝ)-1/2) ≤ Real.exp (-ℓ^2)
  calc
    _ ≤ Real.exp (2*ℓ)*Real.exp (C*ℓ^2-(⌊ℓ^6⌋₊:ℝ)-1/2) :=
      mul_le_mul_of_nonneg_right hPrefactor (Real.exp_nonneg _)
    _ = Real.exp (2*ℓ+(C*ℓ^2-(⌊ℓ^6⌋₊:ℝ)-1/2)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hExponent

end
end AggarwalHuang
