module

public import HalfSpaceKPZ.Polymer.TropicalBrownianMelonCarrier
public import HalfSpaceKPZ.Polymer.BrownianDysonChainTest
public import HalfSpaceKPZ.Polymer.BrownianMelonDysonEdge

/-! # The exact Brownian Dyson law of the native melon and its Airy edge -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The actual tropical melon of independent Brownian motions has the
coalesced Dyson finite-grid law at every rank, in increasing readout order. -/
theorem brownianMelonDysonGridIdentity : BrownianMelonDysonGridIdentity := by
  intro n k t ht hPos
  let T (j : Fin (k+1)) := (t j).toNNReal
  have hTval : (fun j ↦ (T j:ℝ)) = t := funext fun j ↦ Real.coe_toNNReal _ (hPos j).le
  have hT : StrictMono T := by
    intro i j hij
    apply NNReal.coe_lt_coe.mp
    rw [congrFun hTval i,congrFun hTval j]
    exact ht hij
  have hp (j : Fin (k+1)) : 0 < T j := Real.toNNReal_pos.mpr (hPos j)
  rw [map_brownianMelonDriverLaw_grid_eq_tropicalBrownianMelonLaw,← hTval]
  let V (f : C(Fin (n+1) × ℝ,ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) := f (i.rev,(T j:ℝ))
  let μ : Measure C(Fin (n+1) × ℝ,ℝ) := tropicalBrownianMelonLaw n
  have mV : Measurable V := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    ContinuousMap.measurable_eval _
  have : IsFiniteMeasure (μ.map V) := μ.isFiniteMeasure_map V
  change μ.map V = brownianDysonPositiveGridMeasure (fun j ↦ (T j:ℝ))
  apply measure_eq_brownianDysonPositiveGridMeasure_of_productTests n T hT (hp 0)
  intro G hG
  have hm : Measurable (fun x : Fin (k+1) → Fin (n+1) → ℝ ↦ ∏ j, G j (x j)) :=
    Finset.measurable_prod _ fun j _ ↦ (G j).measurable.comp (measurable_pi_apply j)
  rw [integral_map mV.aemeasurable hm.aestronglyMeasurable]
  exact integral_tropicalBrownianMelonLaw_dysonVisibleGrid T hT hp G hG

/-- The actual edge-scaled Brownian melon converges jointly at every
finite set of ranks in the compact-open topology to the parabolic Airy ensemble. -/
theorem tendsto_standardAiryEdgeBrownianMelonLaw :
    Tendsto standardAiryEdgeBrownianMelonLaw atTop
      (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure) :=
  tendsto_standardAiryEdgeBrownianMelonLaw_of_gridIdentity brownianMelonDysonGridIdentity

end HalfSpaceKPZ.Polymer
