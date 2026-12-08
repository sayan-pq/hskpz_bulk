import SixVertexJams.ArcticLatticeFreeBridgeLimit
import SixVertexJams.ClosedBridgeExtension
import SixVertexJams.ClosedBridgeInteriorSupport
import SixVertexJams.AscendingBridgeComparison

namespace SixVertexJams.WindowLowerTail

open Set Filter Brownian LineEnsemble MeasureTheory Dyson
open scoped Topology

noncomputable section

private def reverseBlockHomeomorph (m : ℕ) : Block m ≃ₜ Block m where
  toFun := reverseBlock
  invFun := reverseBlock
  left_inv := reverseBlock_reverseBlock
  right_inv := reverseBlock_reverseBlock
  continuous_toFun := continuous_reverseBlock m
  continuous_invFun := continuous_reverseBlock m

private theorem reverseEndpoint_mono {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : Antitone x) :
    Monotone (x ∘ Fin.rev) :=
  fun _ _ h => hx (Fin.rev_le_rev.mpr h)

private theorem reverseEndpoint_strictMono {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictAnti x) :
    StrictMono (x ∘ Fin.rev) :=
  fun _ _ h => hx (Fin.rev_lt_rev.mpr h)

theorem ae_reverse_InteriorBridgeOrder {m : ℕ} (μ : ProbabilityMeasure (BridgeFamily (m + 1)))
    (hμ : ∀ᵐ L ∂(μ : Measure (BridgeFamily (m + 1))), ∀ t : UnitTime,
      unitTimeZero < t → t < unitTimeOne → StrictMono (fun j => L j t)) :
    ∀ᵐ L ∂(μ.map (continuous_reverseBlock m).measurable.aemeasurable : Measure (Block m)),
      InteriorBridgeOrder L := by
  let e := (reverseBlockHomeomorph m).toMeasurableEquiv
  change ∀ᶠ L in ae ((μ : Measure (Block m)).map e), InteriorBridgeOrder L
  rw [← MeasurableEquiv.map_ae]
  change ∀ᵐ L ∂(μ : Measure (Block m)), InteriorBridgeOrder (e L)
  exact hμ.mono fun L hL t ht₀ ht₁ j k hjk => hL t ht₀ ht₁ (Fin.rev_lt_rev.mpr hjk)

set_option maxHeartbeats 1800000 in
theorem closedFreeBrownianExtension_of_ascending (m : ℕ)
    (hCompare : BridgeEndpointComparison (m + 1))
    (hT : ∀ (x y : closedChamber (m + 1)), BridgeEndpointTightness x y) :
    ClosedFreeBrownianExtension m := by
  intro x y hx hy
  let x' : closedChamber (m + 1) := ⟨x ∘ Fin.rev, reverseEndpoint_mono hx⟩
  let y' : closedChamber (m + 1) := ⟨y ∘ Fin.rev, reverseEndpoint_mono hy⟩
  obtain ⟨μ, hμ⟩ := exists_closedBridgeLimit_of_tightness hCompare (hT x' y')
  let ν := μ.map (continuous_reverseBlock m).measurable.aemeasurable
  let e (i : ℕ) := 1 / (i + 1 : ℝ)
  have he (i : ℕ) : 0 < e i := by dsimp [e]; positivity
  have heT : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let lowerX (i : ℕ) : strictChamber (m + 1) :=
    ⟨freeBridgeLower x (e i) ∘ Fin.rev, reverseEndpoint_strictMono (strictAnti_freeBridgeLower hx (he i))⟩
  let lowerY (i : ℕ) : strictChamber (m + 1) :=
    ⟨freeBridgeLower y (e i) ∘ Fin.rev, reverseEndpoint_strictMono (strictAnti_freeBridgeLower hy (he i))⟩
  let upperX (i : ℕ) : strictChamber (m + 1) :=
    ⟨freeBridgeRaise x (e i) ∘ Fin.rev, reverseEndpoint_strictMono (strictAnti_freeBridgeRaise hx (he i))⟩
  let upperY (i : ℕ) : strictChamber (m + 1) :=
    ⟨freeBridgeRaise y (e i) ∘ Fin.rev, reverseEndpoint_strictMono (strictAnti_freeBridgeRaise hy (he i))⟩
  have hLow (z : Fin (m + 1) → ℝ) : Tendsto
      (fun i => freeBridgeLower z (e i) ∘ Fin.rev) atTop (𝓝 (z ∘ Fin.rev)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_const_nhds (x := z j.rev)).sub (heT.const_mul ((j.rev.val : ℝ) + 1))
    simpa only [freeBridgeLower, Function.comp_apply, mul_zero, sub_zero] using h
  have hHigh (z : Fin (m + 1) → ℝ) : Tendsto
      (fun i => freeBridgeRaise z (e i) ∘ Fin.rev) atTop (𝓝 (z ∘ Fin.rev)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_const_nhds (x := z j.rev)).add (heT.const_mul ((m : ℝ) + 1 - j.rev.val))
    simpa only [freeBridgeRaise, Function.comp_apply, mul_zero, add_zero] using h
  have hlo := hμ lowerX lowerY (hLow x) (hLow y)
  have hhi := hμ upperX upperY (hHigh x) (hHigh y)
  have hOrder := ae_reverse_InteriorBridgeOrder μ (ae_strictInterior_of_closedBridgeLimit
    (x := x') (y := y') (hLow x) (hLow y) hlo)
  refine ⟨ν, e, he, ?_, ?_, hOrder⟩
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlo (continuous_reverseBlock m)
    refine h.congr fun i => Subtype.ext ?_
    exact (freeBrownianBlockLaw_eq_reverse (strictAnti_freeBridgeLower hx (he i))
      (strictAnti_freeBridgeLower hy (he i))).symm
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hhi (continuous_reverseBlock m)
    refine h.congr fun i => Subtype.ext ?_
    exact (freeBrownianBlockLaw_eq_reverse (strictAnti_freeBridgeRaise hx (he i))
      (strictAnti_freeBridgeRaise hy (he i))).symm

end

end SixVertexJams.WindowLowerTail
