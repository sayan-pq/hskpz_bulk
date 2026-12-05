module

public import HalfSpaceKPZ.Polymer.KPZScaledAllRankAcceptance
public import HalfSpaceKPZ.Polymer.KPZScaledRankTightnessInduction
public import HalfSpaceKPZ.Polymer.FullSpaceNarrowWedgeFromContinuousProfiles

/-! # The entire ranked KPZ limit from the scalar fixed-point input -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Weak convergence of the scaled full-space KPZ line ensemble along
every diverging sequence of durations, in the product compact-open topology.
The limiting lines have the parabola `-x²` in these coordinates. -/
@[expose] def WuKPZLineEnsembleConvergence : Prop :=
  ∀ (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n), Tendsto τ atTop atTop →
    ∀ G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n),
      Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop
        (𝓝 parabolicAiryRankedProbabilityLaw)

/-- The continuous Airy top law used by the scalar initial-profile tests is
the actual top projection of the canonical ranked law. -/
theorem map_parabolicAiryRankedProbabilityLaw_top :
    parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0) = parabolicAiryTopLinePathProbability := by
  apply ProbabilityMeasure.toMeasure_injective
  apply existsUnique_parabolicAiryTopLinePathLaw.unique
  · refine ⟨inferInstance,?_⟩
    rw [ProbabilityMeasure.toMeasure_map]
    change (parabolicAiryRankedPathLaw.map (fun f ↦ f 0)).map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = _
    let U (p : ℝ → ℝ) (x : ℝ) := p x-x^2
    have mU : Measurable U := Measurable.of_eval fun x ↦ (measurable_pi_apply x).sub_const _
    have mC : Measurable (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) := Measurable.of_eval ContinuousMap.measurable_eval
    have mTop : Measurable stationaryTopLineOfParabolicEnsemble := Measurable.of_eval fun y ↦
      ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply (0:ℕ))).add_const _
    rw [Measure.map_map mC (measurable_pi_apply (0:ℕ))]
    change _ = airyTopLineProcessLaw.map U
    rw [← parabolicAiryRankedPathLaw_map_stationaryTopLine,Measure.map_map mU mTop]
    congr 1
    funext f y
    change f 0 y = f 0 y+y^2-y^2
    rw [add_sub_cancel_right]
  · exact ⟨inferInstance,map_parabolicAiryTopLinePathProbability_coe⟩

/-- The actual cluster law has simultaneous strict ordering and every
hard Gibbs identity, without any fixed-point identification hypothesis. -/
theorem oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ)) :
    (∀ᵐ f ∂μ.toMeasure, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) ∧
    (∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT)) :=
  oyLargeDurationRankedProbabilityLaw_cluster_hardGibbs_of_tightness τ hτ hScale G
    (isTightMeasureSet_oyLargeDurationRankedPaths Z mZ τ hτ hScale G
      (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G n))) hμ

/-- The compact-open convergence of the full actual ranked ensemble follows
from the compact Lipschitz initial-profile scalar fixed-point limit. -/
theorem tendsto_oyLargeDurationRankedProbabilityLaw_of_compactLipschitzInitialProfiles
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    (hProfiles : FullSHECompactLipschitzInitialProfileLaw Z τ hτ) :
    Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop
      (𝓝 parabolicAiryRankedProbabilityLaw) := by
  apply tendsto_oyLargeDurationRankedProbabilityLaw_of_tightness_topProfile τ hτ hScale G
    (isTightMeasureSet_oyLargeDurationRankedPaths Z mZ τ hτ hScale G
      (fun n ↦ oyGaussianRankedPathVersion_topBlockSoftGibbs (G n)))
  rw [map_parabolicAiryRankedProbabilityLaw_top]
  obtain ⟨X,mX,hX,hL⟩ := exists_tendstoInDistribution_narrowWedgeProfile_of_compactLipschitzInitialProfiles
    Z mZ (fullSHEAiryCrossoverLaw Z) τ hτ hScale hProfiles
  have hEq (n : ℕ) : (oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0) =
      (whiteNoiseLaw.map (X n)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))).map (fun f ↦ f 0) = whiteNoiseLaw.map (X n)
    rw [Measure.map_map (measurable_pi_apply (0:ℕ)) (measurable_oyLargeDurationRankedPaths (G n))]
    apply Measure.map_congr
    filter_upwards [ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G n) Z,hX n] with ω hG hXω
    ext x
    exact (hG x).trans (hXω x).symm
  simp_rw [hEq]
  convert hL.tendsto using 2
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_id.symm

end HalfSpaceKPZ.Polymer
