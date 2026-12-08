import AggarwalHuang.TallDensityQuantileGaps

/-!
# Classical locations and expected counts

The averaged tail hits its mid-rank level exactly. A uniform count-mean
approximation consequently holds at every classical location.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- The integer-indexed finite classical location is the ordinary
mid-rank tail quantile when its total mass is `n/k`. -/
theorem finiteClassicalLocation_nat_midrank
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ)) (j : ℕ) (hj : j < n) :
    finiteClassicalLocation ν n ((j:ℤ)+1)=
      (upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)) : EReal) := by
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hj₀ : ¬(j:ℤ)+1 < 1 := by omega
  have hj₁ : ¬(n:ℤ) < (j:ℤ)+1 := by omega
  simp only [finiteClassicalLocation,if_neg hj₀,if_neg hj₁,hMass,Int.cast_add,
    Int.cast_natCast,Int.cast_one]
  congr 2
  field_simp
  ring

/-- Continuous compactly supported tails attain every in-range
mid-rank level used by the finite classical locations. -/
theorem upperTailQuantile_midrank_attains_level
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    {a b : ℝ} (hSupport : ν (Icc a b)ᶜ=0)
    (hContinuous : Continuous (fun s => ν.real (Ici s))) (j : ℕ) (hj : j < n) :
    ν.real (Ici (upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ))))=
      ((j:ℝ)+1/2)/(k:ℝ) := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hJ : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
  have hLevel : 0 < ((j:ℝ)+1/2)/(k:ℝ) := div_pos (by positivity) hK
  have hLevelMass : ((j:ℝ)+1/2)/(k:ℝ) ≤ ν.real univ := by
    rw [hMass]
    exact div_le_div_of_nonneg_right (by linarith only [hJ]) hK.le
  have hLevels := upperTailQuantile_levels_of_compact_support hSupport hLevel hLevelMass
  exact upperTailQuantile_attains_level hContinuous hLevels.1 hLevels.2

/-- The error between the true expected counts and the deterministic
averaged tail remains the same at all its mid-rank quantiles. -/
theorem midrank_countMean_control
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    {a b : ℝ} (hSupport : ν (Icc a b)ᶜ=0)
    (hContinuous : Continuous (fun s => ν.real (Ici s)))
    (countMean : ℝ → ℝ) {E : ℝ}
    (hMean : ∀ s,|countMean s-(k:ℝ)*ν.real (Ici s)| ≤ E) :
    ∀ j < n,|countMean (upperTailQuantile (fun s => ν.real (Ici s))
      (((j:ℝ)+1/2)/(k:ℝ)))-((j:ℝ)+1/2)| ≤ E := by
  intro j hj
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := hMean (upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)))
  rw [upperTailQuantile_midrank_attains_level hn hk hMass hSupport hContinuous j hj,
    mul_div_cancel₀ _ hK] at h
  exact h

end
end AggarwalHuang
