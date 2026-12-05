module

public import HalfSpaceKPZ.Probability.BrownianContinuous
import HalfSpaceKPZ.Probability.LocalHolderVersions

/-! # Brownian motion as a measurable continuous path -/

public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal

namespace HalfSpaceKPZ

/-- The finite-dimensional Brownian laws determine the law on continuous paths. -/
theorem hasLaw_brownianPath_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (Q : Ω → C(ℝ≥0,ℝ)) (hQ : Measurable Q)
    (hB : IsPreBrownianReal (fun y ω ↦ Q ω y) μ) :
    HasLaw Q brownianPathLaw μ := by
  let U (p : C(ℝ≥0,ℝ)) (y : ℝ≥0) := p y
  have hU : Measurable U := Measurable.of_eval fun y ↦ ContinuousMap.measurable_eval (Y := ℝ) y
  have hr (I : Finset ℝ≥0) : Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hμ : IsProjectiveLimit ((μ.map Q).map U) projectiveFamily := by
    intro I
    rw [Measure.map_map (hr I) hU, Measure.map_map ((hr I).comp hU) hQ]
    exact (hB.hasLaw I).map_eq
  have hν : IsProjectiveLimit (brownianPathLaw.map U) projectiveFamily := by
    intro I
    rw [Measure.map_map (hr I) hU]
    exact (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw I).map_eq
  have hmap := hμ.unique hν
  have hSigma : (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) =
      (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap U := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp,Function.comp_def,U]
  refine ⟨hQ.aemeasurable,?_⟩
  apply Measure.ext
  intro A hA
  have hA' : @MeasurableSet _ ((inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap U) A :=
    hSigma ▸ hA
  obtain ⟨S,hS,rfl⟩ := hA'
  rw [← Measure.map_apply hU hS,hmap,Measure.map_apply hU hS]

/-- A real Brownian motion with almost-surely continuous paths has a
measurable continuous-path version with the canonical Brownian law. -/
theorem exists_measurable_brownianPath_of_isBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) :
    ∃ Q : Ω → C(ℝ≥0,ℝ), Measurable Q ∧ HasLaw Q brownianPathLaw μ ∧
      ∀ᵐ ω ∂μ, ∀ y : ℝ≥0, B y ω = Q ω y := by
  obtain ⟨W,mW,cW,hW⟩ := exists_measurable_continuous_version B
    (fun y ↦ hB.toIsPreBrownianReal.aemeasurable y) hB.cont
  let Q (ω : Ω) : C(ℝ≥0,ℝ) := ⟨fun y ↦ W y ω,cW ω⟩
  have hQ : Measurable Q := ContinuousMap.measurable_iff_eval.mpr fun y ↦
    mW.comp (measurable_prodMk_left (x := y))
  have hpre : IsPreBrownianReal (fun y ω ↦ Q ω y) μ :=
    hB.toIsPreBrownianReal.congr fun y ↦ hW.mono fun ω hω ↦ hω y
  exact ⟨Q,hQ,hasLaw_brownianPath_of_isPreBrownianReal Q hQ hpre,hW⟩

end HalfSpaceKPZ
