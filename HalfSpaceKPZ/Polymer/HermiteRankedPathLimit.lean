module

public import HalfSpaceKPZ.Polymer.HermiteRankedPathLaw
public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Polymer.RankedPathCompactOpen

/-! # Compact-open weak convergence of the exact continuous Hermite edge paths -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Read a fixed finite collection of ranks as a real continuous function
on the product of that discrete rank set and real time. -/
@[expose] def restrictRankedPaths (d : ℕ) (f : ℕ → C(ℝ,ℝ)) : C(Fin (d+1) × ℝ,ℝ) where
  toFun p := f p.1.val p.2
  continuous_toFun := by
    have hRank : Continuous (fun i : Fin (d+1) ↦ f i.val) := continuous_of_discreteTopology
    exact continuous_eval.comp ((hRank.comp continuous_fst).prodMk continuous_snd)

theorem measurable_restrictRankedPaths (d : ℕ) : Measurable (restrictRankedPaths d) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact (ContinuousMap.measurable_eval p.2).comp (measurable_pi_apply p.1.val)

/-- The first `d+1` Hermite path coordinates, with a zero placeholder
when a requested coordinate is absent at small particle numbers. -/
@[expose] def hermiteFiniteRankPathLaw (d n : ℕ) : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ) :=
  (hermiteRankedContinuousPathLaw n).toProbabilityMeasure.map (restrictRankedPaths d)

/-- The first `d+1` stationary Airy lines in the same compact-open space. -/
@[expose] def airyFiniteRankPathLaw (d : ℕ) : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ) :=
  airyRankedContinuousPathLaw.toProbabilityMeasure.map (restrictRankedPaths d)

private def rankCoordinateInclusion {d : ℕ} (p : Fin (d+1) × ℝ) : ℕ × ℝ := (p.1.val,p.2)

private def finiteRankQueryInclusion {d : ℕ} (S : Finset (Fin (d+1) × ℝ))
    (p : S) : (S.image rankCoordinateInclusion : Finset (ℕ × ℝ)) :=
  ⟨rankCoordinateInclusion p.val,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩

private def finiteRankQueryRead {d : ℕ} (S : Finset (Fin (d+1) × ℝ))
    (x : ↥(S.image rankCoordinateInclusion) → ℝ) (p : S) :=
  x (finiteRankQueryInclusion S p)

private theorem continuous_finiteRankQueryRead {d : ℕ} (S : Finset (Fin (d+1) × ℝ)) :
    Continuous (finiteRankQueryRead S) := continuous_pi (fun p ↦ continuous_apply (finiteRankQueryInclusion S p))

private theorem map_restrictRankedPaths_finset {d : ℕ} (μ : Measure (ℕ → C(ℝ,ℝ)))
    (S : Finset (Fin (d+1) × ℝ)) :
    (μ.map (restrictRankedPaths d)).map (fun f : C(Fin (d+1) × ℝ,ℝ) ↦ S.restrict (⇑f)) =
      ((μ.map airyRankedPathEvaluation).map (S.image rankCoordinateInclusion).restrict).map
        (finiteRankQueryRead S) := by
  have mS : Measurable (fun f : C(Fin (d+1) × ℝ,ℝ) ↦ S.restrict (⇑f)) :=
    Measurable.of_eval (fun p ↦ ContinuousMap.measurable_eval p.val)
  have mR := (continuous_finiteRankQueryRead S).measurable
  rw [Measure.map_map mS (measurable_restrictRankedPaths d),
    Measure.map_map (S.image rankCoordinateInclusion).measurable_restrict measurable_airyRankedPathEvaluation,
    Measure.map_map mR ((S.image rankCoordinateInclusion).measurable_restrict.comp
      measurable_airyRankedPathEvaluation)]
  rfl

theorem tendsto_hermiteFiniteRankPathLaw_finset {d : ℕ} (S : Finset (Fin (d+1) × ℝ)) :
    Tendsto (fun n ↦ (hermiteFiniteRankPathLaw d n).map (fun f ↦ S.restrict (⇑f))) atTop
      (𝓝 ((airyFiniteRankPathLaw d).map (fun f ↦ S.restrict (⇑f)))) := by
  let T := S.image rankCoordinateInclusion
  have hHermite (n : ℕ) :
      (hermiteFiniteRankPathLaw d n).map (fun f ↦ S.restrict (⇑f)) =
        (hermiteRankedFinsetLaw n T).map (finiteRankQueryRead S) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((hermiteRankedContinuousPathLaw n).map (restrictRankedPaths d)).map
        (fun f : C(Fin (d+1) × ℝ,ℝ) ↦ S.restrict (⇑f)) =
      (hermiteRankedFinsetLaw n T : Measure _).map (finiteRankQueryRead S)
    rw [map_restrictRankedPaths_finset,hermiteRankedContinuousPathLaw_map_eval,
      hermiteRankedProcessLaw_map_finset]
  have hAiry : (airyFiniteRankPathLaw d).map (fun f ↦ S.restrict (⇑f)) =
      (airyRankedFinsetLaw T).map (finiteRankQueryRead S) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (airyRankedContinuousPathLaw.map (restrictRankedPaths d)).map
        (fun f : C(Fin (d+1) × ℝ,ℝ) ↦ S.restrict (⇑f)) =
      (airyRankedFinsetLaw T : Measure _).map (finiteRankQueryRead S)
    rw [map_restrictRankedPaths_finset,airyRankedContinuousPathLaw_map_eval,
      airyRankedProcessLaw_map_finset]
  simpa only [hHermite,hAiry] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ (tendsto_hermiteRankedFinsetLaw T) (continuous_finiteRankQueryRead S)

theorem hermiteFiniteRankPathLaw_eighthMoment {d : ℕ} (n : ℕ) (i : Fin (d+1)) (s t : ℝ) :
    Integrable (fun f : C(Fin (d+1) × ℝ,ℝ) ↦ (f (i,s)-f (i,t))^8)
        (hermiteFiniteRankPathLaw d n : Measure _) ∧
    (∫ f : C(Fin (d+1) × ℝ,ℝ), (f (i,s)-f (i,t))^8 ∂(hermiteFiniteRankPathLaw d n : Measure _)) ≤
      (549755814016*ouLocalAbsMomentConstant 4)*dist s t^4 := by
  let F (f : C(Fin (d+1) × ℝ,ℝ)) := (f (i,s)-f (i,t))^8
  have mF : Measurable F := ((ContinuousMap.measurable_eval (i,s)).sub
    (ContinuousMap.measurable_eval (i,t))).pow_const 8
  have mR := (measurable_restrictRankedPaths d).aemeasurable (μ := hermiteRankedContinuousPathLaw n)
  change Integrable F ((hermiteRankedContinuousPathLaw n).map (restrictRankedPaths d)) ∧
    (∫ f, F f ∂(hermiteRankedContinuousPathLaw n).map (restrictRankedPaths d)) ≤ _
  rw [integrable_map_measure mF.aestronglyMeasurable mR,integral_map mR mF.aestronglyMeasurable]
  exact hermiteRankedContinuousPathLaw_eighthMoment n i.val s t

/-- In the topology of uniform convergence on compact time intervals,
the exact Hermite families converge jointly at every fixed finite set of ranks. -/
theorem tendsto_hermiteFiniteRankPathLaw (d : ℕ) :
    Tendsto (hermiteFiniteRankPathLaw d) atTop (𝓝 (airyFiniteRankPathLaw d)) := by
  have hC : 0 ≤ (549755814016:ℝ)*ouLocalAbsMomentConstant 4 :=
    mul_nonneg (by norm_num) (ouLocalAbsMomentConstant_nonneg 4)
  exact tendsto_rankedPaths_of_eighthMoment_of_finset_weakLimit
    (μ := hermiteFiniteRankPathLaw d) (ν := airyFiniteRankPathLaw d) hC
    hermiteFiniteRankPathLaw_eighthMoment tendsto_hermiteFiniteRankPathLaw_finset

end HalfSpaceKPZ.Polymer
