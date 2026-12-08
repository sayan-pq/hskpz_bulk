import AHMeasureCompat
import AggarwalHuang.DeterministicProfileAverage

/-!
# Quantile bounds for the averaged profile in Corollary 11.3

Common lower and upper quantile bounds survive probability averaging.
The upper bound uses strict tails above the quantile bound, including
profiles whose densities vanish on intervals.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open scoped ENNReal

noncomputable section

/-- Quantiles of an averaged tail remain in any interval containing
all source quantiles at the same mass level. -/
theorem upperTailQuantile_average_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ → ℝ) (T : ℝ → ℝ) {r a b : ℝ}
    (hInt : ∀ z, Integrable (fun ω => F ω z) P)
    (hAverage : ∀ z, T z=∫ ω,F ω z ∂P)
    (hContinuous : ∀ ω, Continuous (F ω)) (hAntitone : ∀ ω, Antitone (F ω))
    (hSourceNonempty : ∀ ω, ({z : ℝ | r ≤ F ω z}).Nonempty)
    (hSourceBounded : ∀ ω, BddAbove {z : ℝ | r ≤ F ω z})
    (hAverageNonempty : ({z : ℝ | r ≤ T z}).Nonempty)
    (hAverageBounded : BddAbove {z : ℝ | r ≤ T z})
    (hQuantile : ∀ ω, upperTailQuantile (F ω) r ∈ Icc a b) :
    upperTailQuantile T r ∈ Icc a b := by
  constructor
  · have hTail (ω : Ω) : r ≤ F ω a := by
      have hHit := upperTailQuantile_attains_level (hContinuous ω)
        (hSourceNonempty ω) (hSourceBounded ω)
      rw [← hHit]
      exact hAntitone ω (hQuantile ω).1
    have hIntegral := integral_mono (integrable_const r) (hInt a) hTail
    simp only [integral_const,measureReal_univ_eq_one,one_smul] at hIntegral
    apply le_csSup hAverageBounded
    change r ≤ T a
    rw [hAverage]
    exact hIntegral
  · apply csSup_le hAverageNonempty
    intro z hz
    by_contra hNot
    have hAbove : b < z := lt_of_not_ge hNot
    have hStrict (ω : Ω) : F ω z < r := by
      by_contra! h
      have hBound : z ≤ upperTailQuantile (F ω) r := le_csSup (hSourceBounded ω) h
      exact (hAbove.trans_le (hBound.trans (hQuantile ω).2)).false
    have hGapInt : Integrable (fun ω => r-F ω z) P := (integrable_const r).sub (hInt z)
    have hGap : 0 < ∫ ω,r-F ω z ∂P := by
      apply (integral_pos_iff_support_of_nonneg (fun ω => (sub_pos.mpr (hStrict ω)).le) hGapInt).mpr
      have hSupport : Function.support (fun ω => r-F ω z)=univ := by
        ext ω
        simp only [mem_support,mem_univ,iff_true]
        exact (sub_pos.mpr (hStrict ω)).ne'
      rw [hSupport,measure_univ]
      exact zero_lt_one
    rw [integral_sub (integrable_const r) (hInt z),integral_const,
      measureReal_univ_eq_one,one_smul] at hGap
    change r ≤ T z at hz
    rw [hAverage] at hz
    linarith only [hGap,hz]

/-- The mid-rank classical locations of the deterministic averaged
measure obey the same common quantile bounds as the random measures. -/
theorem finiteClassicalLocation_average_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → Measure ℝ) [∀ ω, IsFiniteMeasure (μ ω)]
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : 1 ≤ j) (hj' : j ≤ n)
    {lo hi a b : ℝ} (hMass : 0 < ν.real univ)
    (hSourceMass : ∀ ω, (μ ω).real univ=ν.real univ)
    (hSourceSupport : ∀ ω, μ ω (Icc lo hi)ᶜ=0)
    (hAverageSupport : ν (Icc lo hi)ᶜ=0)
    (hSourceContinuous : ∀ ω, Continuous (fun z => (μ ω).real (Ici z)))
    (hTailMeasurable : ∀ z, Measurable (fun ω => (μ ω).real (Ici z)))
    (hTailAverage : ∀ z, ν.real (Ici z)=∫ ω,(μ ω).real (Ici z) ∂P)
    (hQuantile : ∀ ω, finiteClassicalLocation (μ ω) n j ∈ Icc (a:EReal) (b:EReal)) :
    finiteClassicalLocation ν n j ∈ Icc (a:EReal) (b:EReal) := by
  let r := ν.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ))
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj₀ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₁ : (j:ℝ) ≤ n := by exact_mod_cast hj'
  have hr : 0 < r := div_pos (mul_pos hMass (by linarith only [hj₀])) (by positivity)
  have hrMass : r ≤ ν.real univ := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hj₁]) hMass.le
  have hSourceLevels (ω : Ω) := upperTailQuantile_levels_of_compact_support
    (hSourceSupport ω) hr (by rw [hSourceMass]; exact hrMass)
  have hAverageLevels := upperTailQuantile_levels_of_compact_support hAverageSupport hr hrMass
  have hInt (z : ℝ) : Integrable (fun ω => (μ ω).real (Ici z)) P := by
    apply (integrable_const (ν.real univ)).mono' (hTailMeasurable z).aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (μ := μ ω) (subset_univ _) (measure_ne_top _ _)).trans_eq (hSourceMass ω)
  have hBounds (ω : Ω) : upperTailQuantile (fun z => (μ ω).real (Ici z)) r ∈ Icc a b := by
    have h := hQuantile ω
    simp only [finiteClassicalLocation,if_neg (not_lt.mpr hj),if_neg (not_lt.mpr hj'),
      mem_Icc,EReal.coe_le_coe_iff] at h
    rw [hSourceMass] at h
    exact h
  have hAverageBounds := upperTailQuantile_average_mem_Icc P
    (fun ω z => (μ ω).real (Ici z)) (fun z => ν.real (Ici z)) hInt hTailAverage
    hSourceContinuous (fun ω _ _ h => measureReal_mono (μ := μ ω) (Ici_subset_Ici.mpr h))
    (fun ω => (hSourceLevels ω).1) (fun ω => (hSourceLevels ω).2)
    hAverageLevels.1 hAverageLevels.2 hBounds
  simpa only [finiteClassicalLocation,if_neg (not_lt.mpr hj),if_neg (not_lt.mpr hj'),
    mem_Icc,EReal.coe_le_coe_iff] using hAverageBounds

/-- The compact support and density cap in Corollary 11.3 imply the
source-tail continuity required by the quantile averaging argument. -/
theorem finiteClassicalLocation_average_mem_Icc_of_densities
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → Measure ℝ) [∀ ω, IsFiniteMeasure (μ ω)]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (ρ : Ω → ℝ → ℝ)
    {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : 1 ≤ j) (hj' : j ≤ n)
    {lo hi a b D : ℝ} (hD : 0 ≤ D) (hMass : 0 < ν.real univ)
    (hSourceMass : ∀ ω, (μ ω).real univ=ν.real univ)
    (hDensity : ∀ ω, μ ω=volume.withDensity (fun z => ENNReal.ofReal (ρ ω z)))
    (hSupport : ∀ ω, ∀ z ∉ Icc lo hi, ρ ω z=0)
    (hCap : ∀ ω z, ρ ω z ≤ D*(max 1 (-z))^(3/4:ℝ))
    (hAverageSupport : ν (Icc lo hi)ᶜ=0)
    (hTailMeasurable : ∀ z, Measurable (fun ω => (μ ω).real (Ici z)))
    (hTailAverage : ∀ z, ν.real (Ici z)=∫ ω,(μ ω).real (Ici z) ∂P)
    (hQuantile : ∀ ω, finiteClassicalLocation (μ ω) n j ∈ Icc (a:EReal) (b:EReal)) :
    finiteClassicalLocation ν n j ∈ Icc (a:EReal) (b:EReal) := by
  let C := D*(max 1 (-lo))^(3/4:ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hBound (ω : Ω) (z : ℝ) : ρ ω z ≤ C := by
    by_cases hz : z ∈ Icc lo hi
    · exact (hCap ω z).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (le_max_left ..))
          (max_le_max le_rfl (neg_le_neg hz.1)) (by norm_num)) hD)
    · rw [hSupport ω z hz]
      exact hC
  exact finiteClassicalLocation_average_mem_Icc P μ ν hn hj hj' hMass hSourceMass
    (fun ω => density_support_zero (hDensity ω) (hSupport ω)) hAverageSupport
    (fun ω => boundedDensity_tail_continuous (hDensity ω) hC (hBound ω))
    hTailMeasurable hTailAverage hQuantile

end
end AggarwalHuang
