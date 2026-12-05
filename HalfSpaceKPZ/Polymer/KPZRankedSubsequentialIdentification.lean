module

public import HalfSpaceKPZ.Polymer.KPZHardAiryIdentification
public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceCriterion
public import HalfSpaceKPZ.Polymer.KPZRankedSoftGibbsDilation

/-! # Identifying subsequential limits of actual large-duration ranked KPZ paths -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The ranked KPZ probability measure on the full compact-open path space. -/
@[expose] def oyLargeDurationRankedProbabilityLaw {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) :=
  ⟨whiteNoiseLaw.map (oyLargeDurationRankedPaths G),
    (Measure.isProbabilityMeasure_map_iff (measurable_oyLargeDurationRankedPaths G).aemeasurable).mpr inferInstance⟩

/-- The verified continuous parabolic Airy ensemble as a probability measure. -/
@[expose] def parabolicAiryRankedProbabilityLaw : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) :=
  ⟨parabolicAiryRankedPathLaw,inferInstance⟩

/-- Exact resampling and a lower-tail bound on the soft normalizing mass
identify every ranked cluster point once the joint top path law is known. -/
theorem eq_parabolicAiryRankedProbabilityLaw_of_scaledSoftLimit
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))} {μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto μs atTop (𝓝 μ)) {c : ℕ → ℝ≥0} (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    (hResample : ∀ (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior m k a T
      let I := oySpatialTopBlockWindow m a T
      ∀ᶠ n in atTop, (μs n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μs n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m k a hT (c n)))
    (hAcceptance : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) (η : ℝ≥0∞), 0 < η → ∃ δ : ℝ≥0∞,
      δ ≠ 0 ∧ ∀ᶠ n in atTop, (μs n).toMeasure
        {f | brownianSoftNearestLowerAcceptance m (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 (c n))
          (kpzScaledGibbsAcceptanceParameters m a T f) < δ} ≤ η)
    (hTop : μ.toMeasure.map (fun f ↦ f 0) = parabolicAiryRankedPathLaw.map (fun f ↦ f 0)) :
    μ = parabolicAiryRankedProbabilityLaw := by
  have hOrder := ae_strictAnti_of_tendsto_kpzScaledSoftGibbs_of_acceptance hμ hc
    (fun m a T hT ↦ hResample m 0 a T hT) hAcceptance
  have hGibbs := kpzHardGibbs_of_tendsto_scaledSoftGibbs hμ hc hOrder hResample
  apply ProbabilityMeasure.toMeasure_injective
  exact eq_parabolicAiryRankedPathLaw_of_hardGibbs_topLaw hOrder hGibbs hTop

/-- In actual OY/SHE units, every ranked cluster point is Airy once finite
Toda resampling, the soft normalizer estimates, and the top profile law hold. -/
theorem eq_parabolicAiryRankedProbabilityLaw_of_oyLargeDurationCluster
    (hToda : ActualOYRankedTodaBridgeLaw)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (hScale : Tendsto τ atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (τ n) (hτ n))
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto (fun n ↦ oyLargeDurationRankedProbabilityLaw (G n)) atTop (𝓝 μ))
    (hAcceptance : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) (η : ℝ≥0∞), 0 < η → ∃ δ : ℝ≥0∞,
      δ ≠ 0 ∧ ∀ᶠ n in atTop, whiteNoiseLaw {ω |
        brownianSoftNearestLowerAcceptance m (√2) hT
          (scaledPrefactorExponentialBridgeHamiltonian 2 (landscapeSHEInverseTemperature (τ n)).toNNReal)
          (kpzScaledGibbsAcceptanceParameters m a T (oyLargeDurationRankedPaths (G n) ω)) < δ} ≤ η)
    (hTop : Tendsto (fun n ↦ (oyLargeDurationRankedProbabilityLaw (G n)).map (fun f ↦ f 0))
      atTop (𝓝 (parabolicAiryRankedProbabilityLaw.map (fun f ↦ f 0)))) :
    μ = parabolicAiryRankedProbabilityLaw := by
  let c (n) := (landscapeSHEInverseTemperature (τ n)).toNNReal
  have hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
    have hEq (n) : (c n:ℝ) = landscapeSHEInverseTemperature (τ n) :=
      Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (hτ n)).le
    simpa only [hEq,Function.comp_def] using tendsto_landscapeSHEInverseTemperature.comp hScale
  have hGibbs (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :=
    Eventually.of_forall (f := atTop) fun n ↦ oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n)
      (oyGaussianRankedPathVersion_topBlockSoftGibbs_of_todaBridge hToda (G n)) m k a T hT
  have hProj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ (continuous_apply 0)
  have hProjEq := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hProj hTop)
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map] at hProjEq
  apply eq_parabolicAiryRankedProbabilityLaw_of_scaledSoftLimit hμ hc hGibbs _ hProjEq
  intro m a T hT η hη
  obtain ⟨δ,hδ,hev⟩ := hAcceptance m a T hT η hη
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hev] with n hn
  change (whiteNoiseLaw.map (oyLargeDurationRankedPaths (G n))) _ ≤ η
  rw [Measure.map_apply (measurable_oyLargeDurationRankedPaths (G n))]
  · exact hn
  · apply measurableSet_lt _ measurable_const
    exact (measurable_brownianSoftNearestLowerAcceptance m (√2) hT
      (scaledPrefactorExponentialBridgeHamiltonian 2 (c n))).comp
        (continuous_kpzScaledGibbsAcceptanceParameters m a T).measurable

end HalfSpaceKPZ.Polymer
