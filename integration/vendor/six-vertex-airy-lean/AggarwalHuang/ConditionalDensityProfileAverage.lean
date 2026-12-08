import AggarwalHuang.DeterministicProfileAverage
import AggarwalHuang.ConditionalProfileAverageMean

/-!
# The deterministic density conditioned on the profile good event

This constructs the density in Equation (11.18) directly from measurable
random profiles on the positive-probability good event. The extension
outside that event has no effect on the conditional average.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open scoped ENNReal

noncomputable section

/-- Conditioning on the random-profile good event preserves its mass,
pointwise density bound and support. Its averaged tails are exactly the
conditional averages of the original random tails. -/
theorem exists_conditional_averaged_finiteDensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) (hPos : 0 < P G)
    (ρ : Ω → ℝ → ℝ) (hMeas : Measurable (uncurry ρ))
    {M a b : ℝ} (hInt : ∀ ω ∈ G,Integrable (ρ ω) volume)
    (hMass : ∀ ω ∈ G,(∫ z,ρ ω z)=M) (C : ℝ → ℝ) (hC : ∀ z,0 ≤ C z)
    (hρ : ∀ ω ∈ G,∀ z,0 ≤ ρ ω z ∧ ρ ω z ≤ C z)
    (hSupp : ∀ ω ∈ G,∀ z ∉ Icc a b,ρ ω z=0) :
    ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
      (∀ z,r z=∫ ω,ρ ω z ∂normalizedRestriction P G) ∧ Integrable r volume ∧
      ν=volume.withDensity (fun z => ENNReal.ofReal (r z)) ∧
      IsFiniteMeasure ν ∧ ν.real univ=M ∧
      (∀ z,0 ≤ r z ∧ r z ≤ C z) ∧ (∀ z ∉ Icc a b,r z=0) ∧
      ∀ S : Set ℝ,MeasurableSet S →
        ν.real S=∫ ω,(∫ z in S,ρ ω z) ∂normalizedRestriction P G := by
  classical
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
  obtain ⟨ω₀,hω₀⟩ := nonempty_of_measure_ne_zero hPos.ne'
  let σ : Ω → ℝ → ℝ := fun ω z => if ω ∈ G then ρ ω z else ρ ω₀ z
  have hσMeas : Measurable (uncurry σ) := by
    exact Measurable.ite (measurable_fst hG) hMeas
      ((hMeas.comp (measurable_const.prodMk measurable_id)).comp measurable_snd)
  have hσEq (ω : Ω) (hω : ω ∈ G) : σ ω=ρ ω := by
    funext z
    simp only [σ,if_pos hω]
  have hσInt (ω : Ω) : Integrable (σ ω) volume := by
    by_cases hω : ω ∈ G
    · rw [hσEq ω hω]
      exact hInt ω hω
    · simpa only [σ,if_neg hω] using hInt ω₀ hω₀
  have hσMass (ω : Ω) : (∫ z,σ ω z)=M := by
    by_cases hω : ω ∈ G
    · rw [hσEq ω hω]
      exact hMass ω hω
    · simpa only [σ,if_neg hω] using hMass ω₀ hω₀
  have hσBound (ω : Ω) (z : ℝ) : 0 ≤ σ ω z ∧ σ ω z ≤ C z := by
    by_cases hω : ω ∈ G
    · simpa only [σ,if_pos hω] using hρ ω hω z
    · simpa only [σ,if_neg hω] using hρ ω₀ hω₀ z
  have hσSupp (ω : Ω) (z : ℝ) (hz : z ∉ Icc a b) : σ ω z=0 := by
    by_cases hω : ω ∈ G
    · simpa only [σ,if_pos hω] using hSupp ω hω z hz
    · simpa only [σ,if_neg hω] using hSupp ω₀ hω₀ z hz
  obtain ⟨ν,r,hr,hRI,hν,hνFinite,hνMass,hrBound,hrSupp⟩ :=
    exists_averaged_finiteDensity Q σ hσMeas hσInt hσMass C hC hσBound hσSupp
  have hProd : Integrable (uncurry σ) (Q.prod volume) := by
    apply (integrable_prod_iff hσMeas.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hσInt,?_⟩
    have hNorm (ω : Ω) : (∫ z,‖σ ω z‖)=M := by
      simp_rw [Real.norm_of_nonneg (hσBound ω _).1]
      exact hσMass ω
    change Integrable (fun ω => ∫ z,‖σ ω z‖) Q
    simp_rw [hNorm]
    exact integrable_const M
  refine ⟨ν,r,?_,hRI,hν,hνFinite,hνMass,hrBound,hrSupp,?_⟩
  · intro z
    rw [hr]
    exact integral_congr_ae (hQG.mono fun ω hω => congrFun (hσEq ω hω) z)
  · intro S hS
    have hSet : ν S=ENNReal.ofReal (∫ z in S,r z) := by
      rw [hν,withDensity_apply _ hS]
      exact (ofReal_integral_eq_lintegral_ofReal hRI.integrableOn
        (ae_of_all _ fun z => (hrBound z).1)).symm
    rw [measureReal_def,hSet,ENNReal.toReal_ofReal (integral_nonneg fun z => (hrBound z).1)]
    calc
      _ = ∫ z in S,(∫ ω,σ ω z ∂Q) := by simp_rw [hr]
      _ = ∫ ω,(∫ z in S,σ ω z) ∂Q := integral_average_density_on_set Q σ hProd hS
      _ = _ := integral_congr_ae (hQG.mono fun ω hω => by simp only [σ,if_pos hω])

end
end AggarwalHuang
