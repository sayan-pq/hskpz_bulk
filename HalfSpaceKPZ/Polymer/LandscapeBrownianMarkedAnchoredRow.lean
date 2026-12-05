module

public import HalfSpaceKPZ.Polymer.LandscapeBrownianMarkedRewards
public import HalfSpaceKPZ.Polymer.AirySheetEmpiricalUniqueness
import HalfSpaceKPZ.Polymer.LandscapeSheetIdentification

/-! # Identifying anchored top laws from marked stationary increments -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The source-zero row as a continuous spatial profile. -/
@[expose] def landscapeOriginRow (F : C(ℝ × ℝ,ℝ)) : C(ℝ,ℝ) :=
  F.comp ⟨fun y ↦ (0,y),continuous_const.prodMk continuous_id⟩

theorem continuous_landscapeOriginRow : Continuous landscapeOriginRow :=
  ContinuousMap.continuous_precomp _

/-- A stationary probe retaining the unit endpoint mark and output
increments from the origin. -/
@[expose] def landscapeBrownianMarkedIncrementRewards {ι : Type*}
    (b : ℝ) (y : ι → ℝ) (p : BrownianPathPair × C(ℝ × ℝ,ℝ)) : ℝ × (ι → ℝ) :=
  landscapeBrownianMarkedRewards b (Option.elim · 0 y) (fun f i ↦ f (some i)-f none) p

/-- Marked stationary output increments at all finite target sets
identify the compact-open law of the source-zero row anchored at zero. -/
theorem map_anchoredLandscapeOriginRow_eq_of_brownianMarkedIncrementRewards_eq
    (b : ℝ) (μ₁ μ₂ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) {a : ℝ} (ha : 0 < a)
    (h₁ : ∀ y : ℝ, ∀ᵐ F ∂μ₁.toMeasure, ∃ U : ℝ, ∀ x, F (x,y) ≤ U-a*x^2)
    (h₂ : ∀ y : ℝ, ∀ᵐ F ∂μ₂.toMeasure, ∃ U : ℝ, ∀ x, F (x,y) ≤ U-a*x^2)
    (hSame : ∀ (k : ℕ) (y : Fin k → ℝ),
      (brownianPathPairLaw.prod μ₁.toMeasure).map (landscapeBrownianMarkedIncrementRewards b y) =
      (brownianPathPairLaw.prod μ₂.toMeasure).map (landscapeBrownianMarkedIncrementRewards b y)) :
    (μ₁.map landscapeOriginRow).map anchoredTopProfile = (μ₂.map landscapeOriginRow).map anchoredTopProfile := by
  apply measure_eq_of_map_landscapeVectorEval_dense_eq id denseRange_id
  intro k y
  let q (i : Option (Fin k)) := i.elim (0:ℝ) y
  let obs (v : Option (Fin k) → ℝ) (i : Fin k) := v (some i)-v none
  have cObs : Continuous obs := continuous_pi fun i ↦ (continuous_apply (some i)).sub (continuous_apply none)
  have hEn₁ : ∀ᵐ F ∂μ₁.toMeasure, ∀ i, ∃ U : ℝ, ∀ x, F (x,q i) ≤ U-a*x^2 :=
    ae_all_iff.mpr fun i ↦ h₁ (q i)
  have hEn₂ : ∀ᵐ F ∂μ₂.toMeasure, ∀ i, ∃ U : ℝ, ∀ x, F (x,q i) ≤ U-a*x^2 :=
    ae_all_iff.mpr fun i ↦ h₂ (q i)
  have h := map_landscapeOriginRow_eq_of_brownianMarkedRewards_eq q b obs cObs μ₁ μ₂ ha hEn₁ hEn₂ (hSame k y)
  let E := landscapeVectorEval (id ∘ y)
  have mE : Measurable E := (continuous_landscapeVectorEval _).measurable
  have hObs : (fun F : C(ℝ × ℝ,ℝ) ↦ obs (fun i ↦ F (0,q i))) = E ∘ anchoredTopProfile ∘ landscapeOriginRow := by
    funext F i
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map mE continuous_anchoredTopProfile.measurable,Measure.map_map mE continuous_anchoredTopProfile.measurable,
    Measure.map_map (mE.comp continuous_anchoredTopProfile.measurable) continuous_landscapeOriginRow.measurable,
    Measure.map_map (mE.comp continuous_anchoredTopProfile.measurable) continuous_landscapeOriginRow.measurable]
  rwa [hObs] at h

end HalfSpaceKPZ.Polymer
