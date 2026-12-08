import AggarwalHuang.TallRectangleUpperLocation
import AggarwalHuang.TallRectangleGlobalReduction

/-!
# The completed rectangle estimates at the inner endpoints

The Airy upper comparison and the arbitrary-endpoint downward
snapshot bound together supply the application of Lemma 12.6 in the
global-law proof.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

private theorem innerLocation_fail_subset
    {k m N : ℕ} {B : ℝ} {E : Set Ensemble} (hm : m+1 ≤ N) :
    E \ tallInnerLocationEvent k m B ⊆
      (E \ tallInnerLowerLocationEvent k N B) ∪ (E \ tallInnerUpperLocationEvent k N B) := by
  rintro X ⟨hE,hBad⟩
  by_cases hLo : X ∈ tallInnerLowerLocationEvent k N B
  · right
    refine ⟨hE,?_⟩
    intro hUp
    apply hBad
    intro i hi t ht
    exact ⟨hLo i (hi.trans_le hm) t ht,hUp i (hi.trans_le hm) t ht⟩
  · exact Or.inl ⟨hE,hLo⟩

/-- The checked Airy comparison supplies the exact inner-location
input of Proposition 16.1. -/
theorem hasTallInnerLocationEstimate_of_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    HasTallInnerLocationEstimate μ := by
  intro B hB
  refine ⟨2,by norm_num,?_⟩
  intro δ hδ q hq _
  let P := (tallExactAspectRoot q)^3
  have hP : 0 < P := pow_pos (tallExactAspectRoot_pos hq) _
  filter_upwards [eventually_tallInnerLowerLocationEstimate (P := P) hG hB (half_pos hδ),
    eventually_tallInnerUpperLocationEstimate hG hA hAG hP hB (half_pos hδ)]
    with k hLo hUp m hm
  let N := P*k
  let L := tallExactAspect q
  let E := boundaryTallRectangleEvent N k 4 B L
  change 0 < μ E → μ (E \ tallInnerLocationEvent k m (192*B^3)) ≤ ENNReal.ofReal δ
  intro _
  have hmN : m+1 ≤ N := hm.trans_le (tallExactAspect_count_le hq k).2
  refine (measure_mono (innerLocation_fail_subset hmN)).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hLo L) (hUp L)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),show δ/2+δ/2=δ by ring]

/-- Global profiles now require only fixed-boundary hydrodynamics, the
centred continuum expansion, and the Chapter 4 boundary-removal theorem. -/
theorem hasGlobalLawEstimates_of_continuum_removal_and_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hDecay : HasParabolicDecay μ) (hScale : HasOnScaleEstimates μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hRem : HasTallBoundaryRemovalEstimate μ) : HasGlobalLawEstimates μ :=
  hasGlobalLawEstimates_of_continuum_removal hG hDecay hScale hLimit hEdge
    (hasTallInnerLocationEstimate_of_Airy hG hA hAG) hRem

end

end AggarwalHuang
