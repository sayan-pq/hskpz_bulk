import AHMeasureCompat
import AggarwalHuang.ConditionalDensityProfileAverage

/-!
# Tail bounds for the conditional averaged density

This transfers the two bounds in (11.5) from the random profiles to the
same deterministic averaged profile used in Corollary 11.3.
-/

namespace AggarwalHuang

open Set MeasureTheory Function

noncomputable section

/-- A common tail bound on the random-profile good event holds for
its conditional averaged density at the same threshold. -/
theorem conditional_density_average_tail_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) (hPos : 0 < P G)
    (ρ : Ω → ℝ → ℝ) (hMeas : Measurable (uncurry ρ))
    {M q B : ℝ} (hInt : ∀ ω ∈ G,Integrable (ρ ω) volume)
    (hMass : ∀ ω ∈ G,(∫ z,ρ ω z)=M)
    (hNonneg : ∀ ω ∈ G,∀ z,0 ≤ ρ ω z)
    {ν : Measure ℝ}
    (hAverage : ν.real (Ici q)=∫ ω,(∫ z in Ici q,ρ ω z) ∂normalizedRestriction P G)
    (hBound : ∀ ω ∈ G,(∫ z in Ici q,ρ ω z) ≤ B) :
    ν.real (Ici q) ≤ B := by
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
  have hIntegral : Integrable (fun ω => ∫ z in Ici q,ρ ω z) Q := by
    apply (integrable_const M).mono'
      ((hMeas.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ici q))).measurable.aestronglyMeasurable)
    exact hQG.mono fun ω hω => by
      change ‖∫ z in Ici q,ρ ω z‖ ≤ M
      rw [Real.norm_of_nonneg (integral_nonneg fun z => hNonneg ω hω z)]
      exact (setIntegral_le_integral (hInt ω hω) (ae_of_all _ (hNonneg ω hω))).trans_eq (hMass ω hω)
  have hLe := integral_mono_ae hIntegral (integrable_const B) (hQG.mono hBound)
  rw [hAverage]
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using hLe

end
end AggarwalHuang
