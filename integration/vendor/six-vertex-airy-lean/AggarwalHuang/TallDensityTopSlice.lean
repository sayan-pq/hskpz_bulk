import AggarwalHuang.TallDensityQuantileGaps

/-!
# Keeping the top ranks of a finite-density profile in Section 14.4
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal

noncomputable section

private theorem finiteLocation_level {μ : Measure ℝ} {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hμ : μ.real univ=(n:ℝ)/(k:ℝ)) (j : ℤ) :
    μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ)) = ((j:ℝ)-1/2)/(k:ℝ) := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [hμ]
  field_simp

/-- Restricting a measure to a top tail with exactly `n/k` mass
preserves the upper `n` mid-rank quantiles. -/
theorem finiteClassicalLocation_restrict_topSlice
    {μ : Measure ℝ} [IsFiniteMeasure μ] {n N k : ℕ} (hn : 0 < n) (hk : 0 < k) (hnN : n ≤ N)
    (hμ : μ.real univ=(N:ℝ)/(k:ℝ)) {c : ℝ} (hc : μ.real (Ici c)=(n:ℝ)/(k:ℝ))
    {j : ℤ} (hj : 1 ≤ j) (hj' : j ≤ n) :
    finiteClassicalLocation (μ.restrict (Ici c)) n j = finiteClassicalLocation μ N j := by
  have hN : 0 < N := hn.trans_le hnN
  let ν := μ.restrict (Ici c)
  have hν : ν.real univ = (n:ℝ)/(k:ℝ) := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact hc
  change finiteClassicalLocation ν n j = _
  rw [finiteClassicalLocation,finiteClassicalLocation,if_neg (not_lt.mpr hj),if_neg (not_lt.mpr hj),
    if_neg (not_lt.mpr hj'),if_neg (not_lt.mpr (hj'.trans (by exact_mod_cast hnN : (n:ℤ) ≤ N)))]
  rw [finiteLocation_level hn hk hν,finiteLocation_level hN hk hμ]
  congr 1
  unfold upperTailQuantile
  apply congrArg sSup
  ext x
  have hTail : ν.real (Ici x) = μ.real (Ici (max x c)) := by
    simp only [ν,measureReal_def]
    rw [Measure.restrict_apply measurableSet_Ici, Ici_inter_Ici]
  change ((j:ℝ)-1/2)/(k:ℝ) ≤ ν.real (Ici x) ↔
    ((j:ℝ)-1/2)/(k:ℝ) ≤ μ.real (Ici x)
  rw [hTail]
  by_cases h : c ≤ x
  · simp only [max_eq_left h]
  rw [max_eq_right (le_of_not_ge h),hc]
  have hJr : (j:ℝ) ≤ n := by exact_mod_cast hj'
  have hN' : ((j:ℝ)-1/2)/(k:ℝ) ≤ (n:ℝ)/(k:ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hJr]) (Nat.cast_nonneg _)
  have hIncl := measureReal_mono (μ := μ) (Ici_subset_Ici.mpr (le_of_not_ge h))
    (measure_ne_top _ _)
  rw [hc] at hIncl
  exact ⟨fun _ => hN'.trans hIncl,fun _ => hN'⟩

private theorem restrict_density_as_indicator {μ : Measure ℝ} {ρ : ℝ → ℝ}
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x))) (c : ℝ) :
    μ.restrict (Ici c) = volume.withDensity (fun x => ENNReal.ofReal ((Ici c).indicator ρ x)) := by
  rw [hμ,restrict_withDensity measurableSet_Ici,← withDensity_indicator measurableSet_Ici]
  congr 1
  funext z
  by_cases hz : z ∈ Ici c
  · rw [indicator_of_mem hz,indicator_of_mem hz]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,ENNReal.ofReal_zero]

/-- The mass-cut used to construct the density in (14.20). The
mid-rank just below the retained block gives a valid lower bound
for the cut, including when the original density vanishes on intervals. -/
theorem exists_finiteDensity_topSlice
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ρ : ℝ → ℝ} {a b D : ℝ} {n N k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hnN : n < N) (hD : 1 ≤ D)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hMass : μ.real univ=(N:ℝ)/(k:ℝ))
    (hInt : Integrable ρ) (hSupp : ∀ x ∉ Icc a b, ρ x=0)
    (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ D*(max 1 (-x))^(3/4:ℝ))
    (hRank : ((-D*(((n+1:ℕ):ℝ)/(k:ℝ))^(2/3:ℝ)-D : ℝ) : EReal) ≤
      finiteClassicalLocation μ N (n+1:ℕ)) :
    ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
      ν.real univ=(n:ℝ)/(k:ℝ) ∧ Integrable r ∧
      ν = volume.withDensity (fun x => ENNReal.ofReal (r x)) ∧
      (∀ x, 0 ≤ r x ∧ r x ≤ D*(3*D)^(3/4:ℝ)*Real.sqrt ((n:ℝ)/(k:ℝ))) ∧
      (∀ x ∉ Icc a b, r x=0) ∧
      ∀ j : ℤ, 1≤j → j≤n → finiteClassicalLocation ν n j=finiteClassicalLocation μ N j := by
  let T (x : ℝ) := μ.real (Ici x)
  let d := (n:ℝ)/(k:ℝ)
  let c := upperTailQuantile T d
  have hN : 0 < N := (hk.trans_le hkn).trans hnN
  have hn : 0 < n := hk.trans_le hkn
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hd₁ : 1 ≤ d := (le_div_iff₀ hK).mpr (by rw [one_mul]; exact_mod_cast hkn)
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  have hdN : d ≤ μ.real univ := by
    rw [hMass]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnN.le) hK.le
  let R := D*(max 1 (-a))^(3/4:ℝ)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hB (x : ℝ) : ρ x ≤ R := by
    by_cases hx : x ∈ Icc a b
    · have hx' : max 1 (-x) ≤ max 1 (-a) := max_le_max le_rfl (neg_le_neg hx.1)
      exact (hρ x).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (le_max_left ..)) hx' (by norm_num)) hD₀.le)
    · rw [hSupp x hx]
      exact hR
  have hT : Continuous T := boundedDensity_tail_continuous hμ hR hB
  have hSupp' := density_support_zero hμ hSupp
  have hQ := upperTailQuantile_levels_of_compact_support hSupp' hd hdN
  have hc : T c=d := upperTailQuantile_attains_level hT hQ.1 hQ.2
  let j : ℤ := (n+1:ℕ)
  let s := ((j:ℝ)-1/2)/(k:ℝ)
  have hjN : j ≤ N := by dsimp only [j]; exact_mod_cast (Nat.succ_le_of_lt hnN)
  have hj : 1 ≤ j := by dsimp only [j]; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hds : d ≤ s := by
    change (n:ℝ)/(k:ℝ) ≤ (((n+1:ℕ):ℝ)-1/2)/(k:ℝ)
    apply div_le_div_of_nonneg_right _ hK.le
    push_cast
    linarith
  have hs : 0 < s := hd.trans_le hds
  have hs' : s ≤ μ.real univ := by
    rw [hMass]
    have hJ : (j:ℝ) ≤ N := by exact_mod_cast hjN
    exact div_le_div_of_nonneg_right (by linarith only [hJ]) hK.le
  have hsQ := upperTailQuantile_levels_of_compact_support hSupp' hs hs'
  have hBelow : upperTailQuantile T s ≤ c := csSup_le_csSup hQ.2 hsQ.1 fun _ hx => hds.trans hx
  have hQuantile : finiteClassicalLocation μ N (n+1:ℕ) = (upperTailQuantile T s : EReal) := by
    change finiteClassicalLocation μ N j = _
    rw [finiteClassicalLocation,if_neg (not_lt.mpr hj),if_neg (not_lt.mpr hjN),
      finiteLocation_level hN hk hMass]
  rw [hQuantile,EReal.coe_le_coe_iff] at hRank
  have hCut : -D*(((n+1:ℕ):ℝ)/(k:ℝ))^(2/3:ℝ)-D ≤ c := hRank.trans hBelow
  have hR1 : (((n+1:ℕ):ℝ)/(k:ℝ)) ≤ 2*d := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hK.le
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    push_cast
    linarith only [hn']
  have hPow : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) (by norm_num : (2/3:ℝ) ≤ 1)
  have hDR := (Real.rpow_le_rpow (by positivity : 0≤((n+1:ℕ):ℝ)/(k:ℝ)) hR1
    (by norm_num : (0:ℝ)≤2/3))
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hd.le] at hDR
  have hDR' := hDR.trans (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hd.le _))
  have hdP : 1 ≤ d^(2/3:ℝ) := Real.one_le_rpow hd₁ (by norm_num)
  have hc₀ : -c ≤ (3*D)*d^(2/3:ℝ) := by
    nlinarith only [hCut,mul_le_mul_of_nonneg_left hDR' hD₀.le,
      mul_le_mul_of_nonneg_left hdP hD₀.le]
  let ν := μ.restrict (Ici c)
  let r := (Ici c).indicator ρ
  refine ⟨ν,r,?_,hInt.indicator measurableSet_Ici,restrict_density_as_indicator hμ c,?_,?_,?_⟩
  · change (μ.restrict (Ici c)).real univ=d
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact hc
  · intro x
    have hD' : 0 ≤ 3*D := by positivity
    have hCoef : 0 ≤ D*(3*D)^(3/4:ℝ)*Real.sqrt d := by positivity
    by_cases hx : x ∈ Ici c
    · rw [show r x=ρ x from indicator_of_mem hx _]
      refine ⟨(hρ x).1,(hρ x).2.trans ?_⟩
      have hMax : max 1 (-x) ≤ (3*D)*d^(2/3:ℝ) := max_le
        (one_le_mul_of_one_le_of_one_le (by linarith only [hD]) hdP)
        ((neg_le_neg (show c≤x from hx)).trans hc₀)
      have hP := Real.rpow_le_rpow (zero_le_one.trans (le_max_left ..)) hMax
        (by norm_num : 0 ≤ (3/4:ℝ))
      rw [Real.mul_rpow hD' (Real.rpow_nonneg hd.le _),← Real.rpow_mul hd.le,
        show (2/3:ℝ)*(3/4)=1/2 by norm_num,← Real.sqrt_eq_rpow] at hP
      exact (mul_le_mul_of_nonneg_left hP hD₀.le).trans_eq (mul_assoc ..).symm
    · rw [show r x=0 from indicator_of_notMem hx _]
      exact ⟨le_rfl,hCoef⟩
  · intro x hx
    by_cases hxc : x ∈ Ici c
    · rw [show r x=ρ x from indicator_of_mem hxc _,hSupp x hx]
    · exact indicator_of_notMem hxc _
  · intro v hv hv'
    exact finiteClassicalLocation_restrict_topSlice hn hk hnN.le hMass hc hv hv'

end
end AggarwalHuang
