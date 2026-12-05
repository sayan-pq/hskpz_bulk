module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterMarginals
public import HalfSpaceKPZ.Polymer.AiryRankedShiftRecognition
public import HalfSpaceKPZ.Polymer.KPZRankedConvergenceFromInitialProfiles
public import HalfSpaceKPZ.Probability.FiniteProductOrderIdentification

/-! # Ranked KPZ identification from one-sided top-curve comparisons -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem map_parabolicAiryRankedPathLaw_top_at (x : ℝ) :
    parabolicAiryRankedPathLaw.map (fun f ↦ f 0 x) = gueTracyWidomMeasure.map (fun v ↦ v-x^2) := by
  let A (f : ℕ → C(ℝ,ℝ)) := f 0 x+x^2
  let D (v : ℝ) := v-x^2
  have mA : Measurable A :=
    ((ContinuousMap.measurable_eval x).comp (measurable_pi_apply (0:ℕ))).add_const _
  have mD : Measurable D := measurable_id.sub_const _
  have h : parabolicAiryRankedPathLaw.map A = gueTracyWidomMeasure := by
    have mTop : Measurable stationaryTopLineOfParabolicEnsemble := Measurable.of_eval fun t ↦
      ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply (0:ℕ))).add_const _
    change parabolicAiryRankedPathLaw.map ((fun f : ℝ → ℝ ↦ f x) ∘ stationaryTopLineOfParabolicEnsemble) = _
    rw [← Measure.map_map (measurable_pi_apply x) mTop,parabolicAiryRankedPathLaw_map_stationaryTopLine,
      airyTopLineProcessLaw_map_eval_single]
  rw [← h,Measure.map_map mD mA]
  congr 1
  funext p
  exact (add_sub_cancel_right (p 0 x) (x^2)).symm

/-- A one-sided comparison against increasing top-curve cylinder tests
identifies an actual ranked KPZ cluster, because its coordinate laws already
match the Airy ones. The orientation can be chosen separately on each grid. -/
theorem eq_parabolicAiryRankedProbabilityLaw_of_cluster_top_order
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (hOrder : ∀ s : Finset ℝ,
      let E (f : ℕ → C(ℝ,ℝ)) (i : s) := f 0 i.val
      (∀ g : (s → ℝ) → ℝ, Monotone g → Continuous g → (∃ C : ℝ, ∀ z, |g z| ≤ C) →
        (∫ f, g (E f) ∂μ.toMeasure) ≤ ∫ f, g (E f) ∂parabolicAiryRankedPathLaw) ∨
      (∀ g : (s → ℝ) → ℝ, Monotone g → Continuous g → (∃ C : ℝ, ∀ z, |g z| ≤ C) →
        (∫ f, g (E f) ∂parabolicAiryRankedPathLaw) ≤ ∫ f, g (E f) ∂μ.toMeasure)) :
    μ = parabolicAiryRankedProbabilityLaw := by
  obtain ⟨hOrd,hGibbs⟩ := oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs F mF τ hτ hScale G hμ
  apply ProbabilityMeasure.toMeasure_injective
  apply eq_parabolicAiryRankedPathLaw_of_hardGibbs_topLaw (fun x ↦ hOrd.mono fun _ h ↦ h x) hGibbs
  apply measure_eq_of_map_finset_eval_eq
  intro s
  let E (f : ℕ → C(ℝ,ℝ)) (i : s) := f 0 i.val
  have mE : Measurable E := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval i.val).comp (measurable_pi_apply (0:ℕ))
  let P := μ.toMeasure.map E
  let Q := parabolicAiryRankedPathLaw.map E
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).mpr inferInstance
  have hPoint (i : s) : P.map (fun z ↦ z i) = Q.map (fun z ↦ z i) := by
    unfold P Q
    rw [Measure.map_map (measurable_pi_apply _) mE,Measure.map_map (measurable_pi_apply _) mE]
    change μ.toMeasure.map (fun f ↦ f 0 i.val) = parabolicAiryRankedPathLaw.map (fun f ↦ f 0 i.val)
    rw [map_oyLargeDurationRankedProbabilityLaw_cluster_top_onePoint F mF τ hτ hScale G hμ,
      map_parabolicAiryRankedPathLaw_top_at]
  have hGrid : P = Q := by
    rcases hOrder s with h | h
    · apply HalfSpaceKPZ.eq_of_coordinateLaws_and_monotone_integral_le P Q hPoint
      intro g hmono hcont hbounded
      rw [integral_map mE.aemeasurable hcont.measurable.aestronglyMeasurable,
        integral_map mE.aemeasurable hcont.measurable.aestronglyMeasurable]
      exact h g hmono hcont hbounded
    · symm
      apply HalfSpaceKPZ.eq_of_coordinateLaws_and_monotone_integral_le Q P (fun i ↦ (hPoint i).symm)
      intro g hmono hcont hbounded
      rw [integral_map mE.aemeasurable hcont.measurable.aestronglyMeasurable,
        integral_map mE.aemeasurable hcont.measurable.aestronglyMeasurable]
      exact h g hmono hcont hbounded
  rw [Measure.map_map,Measure.map_map]
  · exact hGrid
  · exact Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i:s).val
  · exact measurable_pi_apply _
  · exact Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i:s).val
  · exact measurable_pi_apply _

end HalfSpaceKPZ.Polymer
