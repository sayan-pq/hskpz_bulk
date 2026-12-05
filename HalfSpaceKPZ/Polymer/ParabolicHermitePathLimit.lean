module

public import HalfSpaceKPZ.Polymer.HermiteRankedPathLimit

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Parabolic Hermite path convergence for finite resampling observations -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def rankedPathParabola (d : ℕ) : C(Fin (d+1) × ℝ,ℝ) :=
  ⟨fun x ↦ x.2^2,continuous_snd.pow 2⟩

/-- Subtract the same parabola from every observed line. -/
def rankedParabolicShift {d : ℕ} (f : C(Fin (d+1) × ℝ,ℝ)) : C(Fin (d+1) × ℝ,ℝ) :=
  f-rankedPathParabola d

theorem rankedParabolicShift_apply {d : ℕ} (f : C(Fin (d+1) × ℝ,ℝ)) (p : Fin (d+1) × ℝ) :
    rankedParabolicShift f p = f p - p.2^2 := by
  unfold rankedParabolicShift rankedPathParabola
  rfl

theorem continuous_rankedParabolicShift (d : ℕ) : Continuous (rankedParabolicShift (d := d)) := by
  unfold rankedParabolicShift
  exact continuous_id.sub continuous_const

/-- The exact finite Hermite edge paths shifted by the manuscript parabola. -/
@[expose] def parabolicHermiteFiniteRankPathLaw (d n : ℕ) : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ) :=
  (hermiteFiniteRankPathLaw d n).map rankedParabolicShift

/-- The first `d+1` parabolic Airy lines in the compact-open topology. -/
@[expose] def parabolicAiryFiniteRankPathLaw (d : ℕ) : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ) :=
  parabolicAiryRankedPathLaw.toProbabilityMeasure.map (restrictRankedPaths d)

theorem parabolicAiryFiniteRankPathLaw_eq_map (d : ℕ) :
    parabolicAiryFiniteRankPathLaw d = (airyFiniteRankPathLaw d).map rankedParabolicShift := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [parabolicAiryFiniteRankPathLaw,airyFiniteRankPathLaw]
  change parabolicAiryRankedPathLaw.map (restrictRankedPaths d) =
    (airyRankedContinuousPathLaw.map (restrictRankedPaths d)).map rankedParabolicShift
  rw [parabolicAiryRankedPathLaw_eq_map,Measure.map_map (measurable_restrictRankedPaths d)
    measurable_parabolicAiryRankedPathShift,Measure.map_map
    (continuous_rankedParabolicShift d).measurable (measurable_restrictRankedPaths d)]
  congr 1
  funext f
  ext p
  change parabolicAiryRankedPathShift f p.1.val p.2 = f p.1.val p.2-p.2^2
  exact parabolicAiryRankedPathShift_apply f p.1.val p.2

/-- The actual finite Hermite edge paths converge jointly after the
parabolic correction, with the canonical parabolic Airy law as limit. -/
theorem tendsto_parabolicHermiteFiniteRankPathLaw (d : ℕ) :
    Tendsto (parabolicHermiteFiniteRankPathLaw d) atTop (𝓝 (parabolicAiryFiniteRankPathLaw d)) := by
  rw [parabolicAiryFiniteRankPathLaw_eq_map]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_hermiteFiniteRankPathLaw d) (continuous_rankedParabolicShift d)

/-- A continuous selection of rank-time observations preserves the
compact-open weak limit. The time domain can be restricted to a compact
interval or to the closed exterior of a resampling interval. -/
theorem tendsto_parabolicHermiteFiniteRankPathLaw_precomp {D : Type*} [TopologicalSpace D]
    [SecondCountableTopology D] [LocallyCompactSpace D] {d : ℕ}
    (e : C(D,Fin (d+1) × ℝ)) :
    Tendsto (fun n ↦ (parabolicHermiteFiniteRankPathLaw d n).map (fun f ↦ f.comp e)) atTop
      (𝓝 ((parabolicAiryFiniteRankPathLaw d).map (fun f ↦ f.comp e))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_parabolicHermiteFiniteRankPathLaw d) (ContinuousMap.continuous_precomp e)

/-- The paths inside a block and the paths specifying its exterior
environment converge jointly, using independent continuous descriptions
of the two sets of rank-time observations. -/
theorem tendsto_parabolicHermiteFiniteRankPathLaw_joint_precomp
    {D U : Type*} [TopologicalSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    [TopologicalSpace U] [SecondCountableTopology U] [LocallyCompactSpace U] {d : ℕ}
    (inside : C(D,Fin (d+1) × ℝ)) (outside : C(U,Fin (d+1) × ℝ)) :
    Tendsto (fun n ↦ (parabolicHermiteFiniteRankPathLaw d n).map (fun f ↦ (f.comp inside,f.comp outside)))
      atTop (𝓝 ((parabolicAiryFiniteRankPathLaw d).map (fun f ↦ (f.comp inside,f.comp outside)))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_parabolicHermiteFiniteRankPathLaw d)
    ((ContinuousMap.continuous_precomp inside).prodMk (ContinuousMap.continuous_precomp outside))

/-- Read a prescribed finite list of ranks without changing the time coordinate. -/
@[expose] def rankedPathInclusion {k d : ℕ} (i : Fin k → Fin (d+1)) :
    C(Fin k × ℝ,Fin (d+1) × ℝ) :=
  ⟨fun p ↦ (i p.1,p.2), (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd⟩

/-- Every given finite selection of parabolic ranks has the corresponding
joint compact-open limit. Ranks in the list need not be consecutive or distinct. -/
theorem tendsto_parabolicHermiteSelectedRanks {k d : ℕ} (i : Fin k → Fin (d+1)) :
    Tendsto (fun n ↦ (parabolicHermiteFiniteRankPathLaw d n).map (fun f ↦ f.comp (rankedPathInclusion i)))
      atTop (𝓝 ((parabolicAiryFiniteRankPathLaw d).map (fun f ↦ f.comp (rankedPathInclusion i)))) :=
  tendsto_parabolicHermiteFiniteRankPathLaw_precomp (rankedPathInclusion i)

end HalfSpaceKPZ.Polymer
