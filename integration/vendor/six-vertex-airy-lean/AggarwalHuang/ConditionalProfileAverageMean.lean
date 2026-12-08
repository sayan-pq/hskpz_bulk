import AHMeasureCompat
import AggarwalHuang.ConditionalProfileMean

/-!
# Conditional averaging of a bounded random profile tail
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- On a positive-probability good event, average the actual bounded
random profile tail. The resulting deterministic tail has exactly the
expectation error stated in (11.20). -/
theorem conditional_profile_tail_average_mean_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) (hPos : 0 < P G)
    {H T : Ω → ℝ} (hHM : Measurable H) (hTM : Measurable T)
    {n ε : ℝ} (hn : 0 ≤ n) (hε : 0 ≤ ε)
    (hH : ∀ ω,H ω ∈ Icc (0:ℝ) n)
    (hT : ∀ ω ∈ G,T ω ∈ Icc (0:ℝ) n)
    (hNear : ∀ ω ∈ G,|H ω-T ω| ≤ ε) :
    let A := ∫ ω,T ω ∂normalizedRestriction P G
    A ∈ Icc (0:ℝ) n ∧ |(∫ ω,H ω ∂P)-A| ≤ ε+n*P.real Gᶜ := by
  intro A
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
  have hPG : ∀ᵐ ω ∂P.restrict G,ω ∈ G := ae_restrict_mem hG
  have hHI : Integrable H P := (integrable_const n).mono' hHM.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (hH ω).1]
    exact (hH ω).2)
  have hTI : IntegrableOn T G P :=
    (integrable_const n).mono' hTM.aestronglyMeasurable (hPG.mono fun ω hω => by
      rw [Real.norm_of_nonneg (hT ω hω).1]
      exact (hT ω hω).2)
  have hTQ : Integrable T Q :=
    (integrable_const n).mono' hTM.aestronglyMeasurable (hQG.mono fun ω hω => by
      rw [Real.norm_of_nonneg (hT ω hω).1]
      exact (hT ω hω).2)
  have hA : A ∈ Icc (0:ℝ) n := by
    constructor
    · exact integral_nonneg_of_ae (hQG.mono fun ω hω => (hT ω hω).1)
    · have h := integral_mono_ae hTQ (integrable_const n) (hQG.mono fun ω hω => (hT ω hω).2)
      simpa only [integral_const,measureReal_univ_eq_one,one_smul] using h
  exact ⟨hA,abs_integral_sub_conditional_profile_mean_le P hG hHI hTI hn hε
    hH hA hNear (setIntegral_eq_mass_mul_normalizedRestriction P G hPos T)⟩

end
end AggarwalHuang
