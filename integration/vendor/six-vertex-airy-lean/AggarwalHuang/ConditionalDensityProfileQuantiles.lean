import AggarwalHuang.ConditionalProfileQuantiles

/-!
# Classical-location bounds for the conditional averaged density

This version starts with the original random densities. Their finiteness
and tail continuity are derived on the good event from their actual
mass, support and density bound.
-/

namespace AggarwalHuang

open Set MeasureTheory Function

noncomputable section

/-- The conditional averaged density retains common classical-location
bounds of the good random density profiles, including the depth bounds
in (11.14). No properties of the random densities outside `G` are needed. -/
theorem finiteClassicalLocation_conditional_density_average_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) (hPos : 0 < P G)
    (ρ : Ω → ℝ → ℝ) (hMeas : Measurable (uncurry ρ))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : 1 ≤ j) (hj' : j ≤ n)
    {a b lo hi R : ℝ} (hR : 0 ≤ R) (hMass : 0 < ν.real univ)
    (hInt : ∀ ω ∈ G,Integrable (ρ ω) volume)
    (hSourceMass : ∀ ω ∈ G,(∫ q,ρ ω q)=ν.real univ)
    (hρ : ∀ ω ∈ G,∀ q,0 ≤ ρ ω q ∧ ρ ω q ≤ R*(max 1 (-q))^(3/4:ℝ))
    (hSupp : ∀ ω ∈ G,∀ q ∉ Icc a b,ρ ω q=0)
    (hAverageSupport : ν (Icc a b)ᶜ=0)
    (hTailAverage : ∀ q,ν.real (Ici q)=∫ ω,(∫ z in Ici q,ρ ω z) ∂normalizedRestriction P G)
    (hQuantile : ∀ ω ∈ G,
      finiteClassicalLocation (volume.withDensity (fun q => ENNReal.ofReal (ρ ω q))) n j ∈
        Icc (lo:EReal) (hi:EReal)) :
    finiteClassicalLocation ν n j ∈ Icc (lo:EReal) (hi:EReal) := by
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
  let F := fun ω q => ∫ z in Ici q,ρ ω z
  let level := ν.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ))
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj₀ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₁ : (j:ℝ) ≤ n := by exact_mod_cast hj'
  have hLevelPos : 0 < level := div_pos (mul_pos hMass (by linarith only [hj₀])) (by positivity)
  have hLevelMass : level ≤ ν.real univ := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hj₁]) hMass.le
  have hIntF (q : ℝ) : Integrable (fun ω => F ω q) Q := by
    apply (integrable_const (ν.real univ)).mono'
      ((hMeas.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ici q))).measurable.aestronglyMeasurable)
    exact hQG.mono fun ω hω => by
      change ‖∫ z in Ici q,ρ ω z‖ ≤ ν.real univ
      rw [Real.norm_of_nonneg (integral_nonneg fun z => (hρ ω hω z).1)]
      exact (setIntegral_le_integral (hInt ω hω) (ae_of_all _ fun z => (hρ ω hω z).1)).trans_eq
        (hSourceMass ω hω)
  have hSource : ∀ᵐ ω ∂Q,Continuous (F ω) ∧ Antitone (F ω) ∧
      ({q : ℝ | level ≤ F ω q}).Nonempty ∧ BddAbove {q : ℝ | level ≤ F ω q} ∧
      upperTailQuantile (F ω) level ∈ Icc lo hi := hQG.mono fun ω hω => by
    let μ := volume.withDensity (fun q => ENNReal.ofReal (ρ ω q))
    have hμU : μ univ=ENNReal.ofReal (ν.real univ) := by
      rw [show μ=volume.withDensity (fun q => ENNReal.ofReal (ρ ω q)) from rfl,
        withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hInt ω hω)
          (ae_of_all _ fun q => (hρ ω hω q).1),hSourceMass ω hω]
    haveI : IsFiniteMeasure μ := ⟨by rw [hμU]; exact ENNReal.ofReal_lt_top⟩
    have hμMass : μ.real univ=ν.real univ := by
      rw [measureReal_def,hμU,ENNReal.toReal_ofReal hMass.le]
    have hμF (q : ℝ) : μ.real (Ici q)=F ω q := by
      have hμQ : μ (Ici q)=ENNReal.ofReal (∫ z in Ici q,ρ ω z) := by
        rw [show μ=volume.withDensity (fun q => ENNReal.ofReal (ρ ω q)) from rfl,
          withDensity_apply _ measurableSet_Ici]
        exact (ofReal_integral_eq_lintegral_ofReal (hInt ω hω).integrableOn
          (ae_of_all _ fun z => (hρ ω hω z).1)).symm
      rw [measureReal_def,hμQ,ENNReal.toReal_ofReal
        (integral_nonneg fun z => (hρ ω hω z).1)]
    let B := R*(max 1 (-a))^(3/4:ℝ)
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hBound (q : ℝ) : ρ ω q ≤ B := by
      by_cases hq : q ∈ Icc a b
      · exact (hρ ω hω q).2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (zero_le_one.trans (le_max_left ..))
            (max_le_max le_rfl (neg_le_neg hq.1)) (by norm_num)) hR)
      · rw [hSupp ω hω q hq]
        exact hB
    have hμContinuous := boundedDensity_tail_continuous (μ := μ) rfl hB hBound
    have hLevels := upperTailQuantile_levels_of_compact_support
      (density_support_zero (μ := μ) rfl (hSupp ω hω)) hLevelPos
      (hLevelMass.trans_eq hμMass.symm)
    have hFunction : (fun q => μ.real (Ici q))=F ω := funext hμF
    rw [hFunction] at hμContinuous
    simp_rw [hμF] at hLevels
    refine ⟨hμContinuous,?_,hLevels.1,hLevels.2,?_⟩
    · intro q r hqr
      rw [← hμF,← hμF]
      exact measureReal_mono (μ := μ) (Ici_subset_Ici.mpr hqr)
    · have h := hQuantile ω hω
      change finiteClassicalLocation μ n j ∈ _ at h
      simp only [finiteClassicalLocation,if_neg (not_lt.mpr hj),if_neg (not_lt.mpr hj'),
        mem_Icc,EReal.coe_le_coe_iff,hμMass] at h
      rw [hFunction] at h
      exact h
  have hAverageLevels := upperTailQuantile_levels_of_compact_support
    hAverageSupport hLevelPos hLevelMass
  have h := upperTailQuantile_average_mem_Icc_of_ae Q F (fun q => ν.real (Ici q))
    hIntF hTailAverage hSource hAverageLevels.1 hAverageLevels.2
  simpa only [finiteClassicalLocation,if_neg (not_lt.mpr hj),if_neg (not_lt.mpr hj'),
    mem_Icc,EReal.coe_le_coe_iff] using h

end
end AggarwalHuang
