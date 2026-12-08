import AHMeasureCompat
import AggarwalHuang.AveragedProfileQuantiles
import AggarwalHuang.ConditionalDensityProfileAverage

/-!
# Quantile bounds after conditioning on the random-profile good event
-/

namespace AggarwalHuang

open Set MeasureTheory Function

noncomputable section

/-- Common bounds on the source quantiles are needed only almost
surely for quantiles of their averaged tails. -/
theorem upperTailQuantile_average_mem_Icc_of_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ → ℝ) (T : ℝ → ℝ) {r a b : ℝ}
    (hInt : ∀ z,Integrable (fun ω => F ω z) P)
    (hAverage : ∀ z,T z=∫ ω,F ω z ∂P)
    (hSource : ∀ᵐ ω ∂P,Continuous (F ω) ∧ Antitone (F ω) ∧
      ({z : ℝ | r ≤ F ω z}).Nonempty ∧ BddAbove {z : ℝ | r ≤ F ω z} ∧
      upperTailQuantile (F ω) r ∈ Icc a b)
    (hAverageNonempty : ({z : ℝ | r ≤ T z}).Nonempty)
    (hAverageBounded : BddAbove {z : ℝ | r ≤ T z}) :
    upperTailQuantile T r ∈ Icc a b := by
  constructor
  · have hTail : ∀ᵐ ω ∂P,r ≤ F ω a := hSource.mono fun ω hω => by
      have hHit := upperTailQuantile_attains_level hω.1 hω.2.2.1 hω.2.2.2.1
      rw [← hHit]
      exact hω.2.1 hω.2.2.2.2.1
    have hIntegral := integral_mono_ae (integrable_const r) (hInt a) hTail
    simp only [integral_const,measureReal_univ_eq_one,one_smul] at hIntegral
    apply le_csSup hAverageBounded
    change r ≤ T a
    rw [hAverage]
    exact hIntegral
  · apply csSup_le hAverageNonempty
    intro z hz
    by_contra hNot
    have hAbove : b < z := lt_of_not_ge hNot
    have hStrict : ∀ᵐ ω ∂P,F ω z < r := hSource.mono fun ω hω => by
      by_contra! h
      have hBound : z ≤ upperTailQuantile (F ω) r := le_csSup hω.2.2.2.1 h
      exact (hAbove.trans_le (hBound.trans hω.2.2.2.2.2)).false
    have hGapInt : Integrable (fun ω => r-F ω z) P := (integrable_const r).sub (hInt z)
    have hGapNon : ∀ᵐ ω ∂P,0 ≤ r-F ω z := hStrict.mono fun _ h => sub_nonneg.mpr h.le
    have hGap : 0 < ∫ ω,r-F ω z ∂P := by
      by_contra! hLe
      have hZero := le_antisymm hLe (integral_nonneg_of_ae hGapNon)
      have hAE := (integral_eq_zero_iff_of_nonneg_ae hGapNon hGapInt).mp hZero
      obtain ⟨ω,hω⟩ := (hStrict.and hAE).exists
      change F ω z < r ∧ r-F ω z=0 at hω
      linarith only [hω.1,hω.2]
    rw [integral_sub (integrable_const r) (hInt z),integral_const,
      measureReal_univ_eq_one,one_smul] at hGap
    change r ≤ T z at hz
    rw [hAverage] at hz
    linarith only [hGap,hz]

/-- The deterministic density conditioned on the good event retains
any common bounds for the finite classical locations of the good profiles. -/
theorem finiteClassicalLocation_conditional_average_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) (hPos : 0 < P G)
    (μ : Ω → Measure ℝ) [∀ ω,IsFiniteMeasure (μ ω)]
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : 1 ≤ j) (hj' : j ≤ n)
    {lo hi a b : ℝ} (hMass : 0 < ν.real univ)
    (hSourceMass : ∀ ω ∈ G,(μ ω).real univ=ν.real univ)
    (hSourceSupport : ∀ ω ∈ G,μ ω (Icc lo hi)ᶜ=0)
    (hAverageSupport : ν (Icc lo hi)ᶜ=0)
    (hSourceContinuous : ∀ ω ∈ G,Continuous (fun z => (μ ω).real (Ici z)))
    (hTailMeasurable : ∀ z,Measurable (fun ω => (μ ω).real (Ici z)))
    (hTailAverage : ∀ z,ν.real (Ici z)=∫ ω,(μ ω).real (Ici z) ∂normalizedRestriction P G)
    (hQuantile : ∀ ω ∈ G,finiteClassicalLocation (μ ω) n j ∈ Icc (a:EReal) (b:EReal)) :
    finiteClassicalLocation ν n j ∈ Icc (a:EReal) (b:EReal) := by
  let Q := normalizedRestriction P G
  haveI : IsProbabilityMeasure Q := ⟨by
    change normalizedRestriction P G univ=1
    rw [normalizedRestriction,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,
      ENNReal.inv_mul_cancel hPos.ne' (measure_ne_top P G)]⟩
  have hQG : ∀ᵐ ω ∂Q,ω ∈ G := by
    rw [ae_iff]
    change normalizedRestriction P G Gᶜ=0
    rw [normalizedRestriction,Measure.smul_apply,Measure.restrict_apply hG.compl,
      compl_inter_self,measure_empty,smul_zero]
  let r := ν.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ))
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj₀ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₁ : (j:ℝ) ≤ n := by exact_mod_cast hj'
  have hr : 0 < r := div_pos (mul_pos hMass (by linarith only [hj₀])) (by positivity)
  have hrMass : r ≤ ν.real univ := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hj₁]) hMass.le
  have hAverageLevels := upperTailQuantile_levels_of_compact_support hAverageSupport hr hrMass
  have hInt (z : ℝ) : Integrable (fun ω => (μ ω).real (Ici z)) Q := by
    apply (integrable_const (ν.real univ)).mono' (hTailMeasurable z).aestronglyMeasurable
    exact hQG.mono fun ω hω => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (μ := μ ω) (subset_univ _) (measure_ne_top _ _)).trans_eq (hSourceMass ω hω)
  have hSource : ∀ᵐ ω ∂Q,Continuous (fun z => (μ ω).real (Ici z)) ∧
      Antitone (fun z => (μ ω).real (Ici z)) ∧
      ({z : ℝ | r ≤ (μ ω).real (Ici z)}).Nonempty ∧
      BddAbove {z : ℝ | r ≤ (μ ω).real (Ici z)} ∧
      upperTailQuantile (fun z => (μ ω).real (Ici z)) r ∈ Icc a b :=
    hQG.mono fun ω hω => by
      have hLevels := upperTailQuantile_levels_of_compact_support
        (hSourceSupport ω hω) hr (by rw [hSourceMass ω hω]; exact hrMass)
      refine ⟨hSourceContinuous ω hω,fun _ _ h =>
        measureReal_mono (μ := μ ω) (Ici_subset_Ici.mpr h),hLevels.1,hLevels.2,?_⟩
      have h := hQuantile ω hω
      simp only [finiteClassicalLocation,if_neg (not_lt.mpr hj),if_neg (not_lt.mpr hj'),
        mem_Icc,EReal.coe_le_coe_iff] at h
      rw [hSourceMass ω hω] at h
      exact h
  have h := upperTailQuantile_average_mem_Icc_of_ae Q
    (fun ω z => (μ ω).real (Ici z)) (fun z => ν.real (Ici z)) hInt hTailAverage
    hSource hAverageLevels.1 hAverageLevels.2
  simpa only [finiteClassicalLocation,if_neg (not_lt.mpr hj),if_neg (not_lt.mpr hj'),
    mem_Icc,EReal.coe_le_coe_iff] using h

end
end AggarwalHuang
