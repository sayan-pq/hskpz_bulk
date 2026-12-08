import AHMeasureCompat
import AggarwalHuang.TallDensityTopSlice
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The averaged density in Corollary 11.3

The probability measure may be the original law conditioned on the
random-profile good event. Averaging preserves mass, support and the
pointwise density cap.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open scoped ENNReal

noncomputable section

/-- Averaging the actual random densities in (11.18) gives a finite
deterministic density with the same uniform bounds. -/
theorem exists_averaged_finiteDensity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Ω → ℝ → ℝ) (hMeas : Measurable (uncurry ρ))
    (hInt : ∀ ω,Integrable (ρ ω) volume) {M a b : ℝ}
    (hMass : ∀ ω,(∫ z,ρ ω z)=M) (C : ℝ → ℝ) (hC : ∀ z,0 ≤ C z)
    (hρ : ∀ ω z,0 ≤ ρ ω z ∧ ρ ω z ≤ C z)
    (hSupp : ∀ ω,∀ z ∉ Icc a b,ρ ω z=0) :
    ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
      (∀ z,r z=∫ ω,ρ ω z ∂P) ∧ Integrable r volume ∧
      ν=volume.withDensity (fun z => ENNReal.ofReal (r z)) ∧
      IsFiniteMeasure ν ∧ ν.real univ=M ∧
      (∀ z,0 ≤ r z ∧ r z ≤ C z) ∧ (∀ z ∉ Icc a b,r z=0) := by
  have hNorm (ω : Ω) : (∫ z,‖ρ ω z‖)=M := by
    simp_rw [Real.norm_of_nonneg (hρ ω _).1]
    exact hMass ω
  have hProd : Integrable (uncurry ρ) (P.prod volume) := by
    apply (integrable_prod_iff hMeas.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hInt,?_⟩
    change Integrable (fun ω => ∫ z,‖ρ ω z‖) P
    simp_rw [hNorm]
    exact integrable_const M
  let r := fun z => ∫ ω,ρ ω z ∂P
  have hRI : Integrable r volume := hProd.integral_prod_right
  have hSection (z : ℝ) : Integrable (fun ω => ρ ω z) P := by
    have hMz : Measurable (fun ω => ρ ω z) := hMeas.comp (measurable_id.prodMk measurable_const)
    exact (integrable_const (C z)).mono' hMz.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hρ ω z).1]
      exact (hρ ω z).2)
  have hRC (z : ℝ) : 0 ≤ r z ∧ r z ≤ C z := by
    refine ⟨integral_nonneg (fun ω => (hρ ω z).1),?_⟩
    have h := integral_mono (hSection z) (integrable_const (C z)) (fun ω => (hρ ω z).2)
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using h
  have hRM : (∫ z,r z)=M := by
    rw [show (∫ z,r z)=∫ ω,(∫ z,ρ ω z) ∂P from (integral_integral_swap hProd).symm]
    simp only [hMass,integral_const,measureReal_univ_eq_one,one_smul]
  let ν := volume.withDensity (fun z => ENNReal.ofReal (r z))
  have hNU : ν univ=ENNReal.ofReal M := by
    rw [show ν=volume.withDensity (fun z => ENNReal.ofReal (r z)) from rfl,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hRI (ae_of_all _ fun z => (hRC z).1),hRM]
  haveI : IsFiniteMeasure ν := ⟨by rw [hNU]; exact ENNReal.ofReal_lt_top⟩
  have hM : 0 ≤ M := by rw [← hRM]; exact integral_nonneg (fun z => (hRC z).1)
  refine ⟨ν,r,fun _ => rfl,hRI,rfl,inferInstance,?_,hRC,?_⟩
  · rw [measureReal_def,hNU,ENNReal.toReal_ofReal hM]
  · intro z hz
    dsimp only [r]
    simp only [hSupp _ z hz,integral_zero]

/-- The tail of the averaged density is the averaged random tail,
by Fubini, as used to define the deterministic profile in (11.18). -/
theorem integral_average_density_on_set
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (ρ : Ω → ℝ → ℝ) (hProd : Integrable (uncurry ρ) (P.prod volume))
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ z in S,(∫ ω,ρ ω z ∂P)) = ∫ ω,(∫ z in S,ρ ω z) ∂P := by
  let g := fun ω z => S.indicator (ρ ω) z
  have hG : Integrable (uncurry g) (P.prod volume) := by
    exact hProd.indicator (measurable_snd hS)
  have hSwap := integral_integral_swap hG
  have hInner (z : ℝ) : (∫ ω,g ω z ∂P)=S.indicator (fun z => ∫ ω,ρ ω z ∂P) z := by
    by_cases hz : z ∈ S <;> simp [g,hz]
  rw [← integral_indicator hS]
  calc
    _ = ∫ z,(∫ ω,g ω z ∂P) := by simp_rw [hInner]
    _ = ∫ ω,(∫ z,g ω z) ∂P := hSwap.symm
    _ = _ := by simp only [g,integral_indicator hS]

end
end AggarwalHuang
