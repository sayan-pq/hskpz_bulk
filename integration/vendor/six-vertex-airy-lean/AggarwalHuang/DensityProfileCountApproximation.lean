import AggarwalHuang.RandomProfileCountApproximation

/-!
# Equation (11.19) for bounded-density classical-location brackets
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Counts commute with a positive height rescaling. -/
theorem gueCountAbove_positive_scale {ι : Type*} [Fintype ι]
    {scale : ℝ} (hScale : 0 < scale) (s : ℝ) (x : ι → ℝ) :
    gueCountAbove s (fun i => scale*x i)=gueCountAbove (s/scale) x := by
  classical
  unfold gueCountAbove
  apply Finset.sum_congr rfl
  intro i _
  have h : s < scale*x i ↔ s/scale < x i := by
    rw [div_lt_iff₀ hScale,mul_comm (x i) scale]
  simp only [h]

/-- The random-profile brackets imply the exact deterministic count
error, including the half-rank and density-times-height-tolerance costs. -/
theorem boundedDensity_count_error_of_classical_brackets
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ : ℝ → ℝ} {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    (hν : ν=volume.withDensity (fun q => ENNReal.ofReal (ρ q)))
    {a b D δ : ℝ} (hSupp : ∀ q ∉ Icc a b,ρ q=0)
    (hD : 0 ≤ D) (hρ : ∀ q,ρ q ≤ D) (hδ : 0 ≤ δ)
    (x : Fin n → ℝ) (hx : Antitone x) (m : ℕ)
    (hBand : ∀ i : Fin n,
      finiteClassicalLocation ν n ((i.val:ℤ)+1+(m:ℤ))-(δ:EReal) ≤ (x i:EReal) ∧
      (x i:EReal) ≤ finiteClassicalLocation ν n ((i.val:ℤ)+1-(m:ℤ))+(δ:EReal)) :
    ∀ s,|(gueCountAbove s x:ℝ)-(k:ℝ)*ν.real (Ici s)| ≤
      (m:ℝ)+1/2+(k:ℝ)*D*δ := by
  let T := fun s => ν.real (Ici s)
  let Γ := fun j : ℕ => upperTailQuantile T (((j:ℝ)+1/2)/(k:ℝ))
  have hkReal : 0 < (k:ℝ) := by exact_mod_cast hk
  have hTBound (s : ℝ) : T s ∈ Icc (0:ℝ) ((n:ℝ)/(k:ℝ)) := by
    refine ⟨measureReal_nonneg,?_⟩
    exact (measureReal_mono (μ := ν) (subset_univ _)).trans_eq hMass
  have hLevel (j : ℕ) (hj : j < n) : T (Γ j)=((j:ℝ)+1/2)/(k:ℝ) :=
    upperTailQuantile_midrank_attains_level hn hk hMass (density_support_zero hν hSupp)
      (boundedDensity_tail_continuous hν hD hρ) j hj
  have hRealBand (i : Fin n) :
      (i.val+m < n → Γ (i.val+m)-δ ≤ x i) ∧
      (m ≤ i.val → x i ≤ Γ (i.val-m)+δ) := by
    constructor
    · intro hRank
      have h := (hBand i).1
      have hIndex : (i.val:ℤ)+1+(m:ℤ)=((i.val+m:ℕ):ℤ)+1 := by omega
      rw [hIndex,finiteClassicalLocation_nat_midrank hn hk hMass (i.val+m) hRank,
        ← EReal.coe_sub] at h
      exact EReal.coe_le_coe_iff.mp h
    · intro hRank
      have h := (hBand i).2
      have hIndex : (i.val:ℤ)+1-(m:ℤ)=((i.val-m:ℕ):ℤ)+1 := by omega
      rw [hIndex,finiteClassicalLocation_nat_midrank hn hk hMass (i.val-m) (by omega),
        ← EReal.coe_add] at h
      exact EReal.coe_le_coe_iff.mp h
  exact count_error_of_rank_brackets x hx T
    (fun s t h => measureReal_mono (μ := ν) (Ici_subset_Ici.mpr h)) Γ hkReal hD hδ
    hTBound (boundedDensity_tail_abs_sub_le hν hD hρ) hLevel m hRealBand

/-- The same count conversion in the original bridge coordinates,
when the profile describes positively rescaled heights. -/
theorem boundedDensity_count_error_of_scaled_classical_brackets
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ : ℝ → ℝ} {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    (hν : ν=volume.withDensity (fun q => ENNReal.ofReal (ρ q)))
    {a b D δ scale : ℝ} (hSupp : ∀ q ∉ Icc a b,ρ q=0)
    (hD : 0 ≤ D) (hρ : ∀ q,ρ q ≤ D) (hδ : 0 ≤ δ) (hScale : 0 < scale)
    (x : Fin n → ℝ) (hx : Antitone x) (m : ℕ)
    (hBand : ∀ i : Fin n,
      finiteClassicalLocation ν n ((i.val:ℤ)+1+(m:ℤ))-(δ:EReal) ≤ ((scale*x i:ℝ):EReal) ∧
      ((scale*x i:ℝ):EReal) ≤ finiteClassicalLocation ν n ((i.val:ℤ)+1-(m:ℤ))+(δ:EReal)) :
    ∀ s,|(gueCountAbove (s/scale) x:ℝ)-(k:ℝ)*ν.real (Ici s)| ≤
      (m:ℝ)+1/2+(k:ℝ)*D*δ := by
  have hAnti : Antitone (fun i => scale*x i) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (hx h) hScale.le
  have h := boundedDensity_count_error_of_classical_brackets hn hk hMass hν hSupp
    hD hρ hδ (fun i => scale*x i) hAnti m hBand
  intro s
  simpa only [gueCountAbove_positive_scale hScale] using h s

end
end AggarwalHuang
