import SixVertexJams.ClosedBridgeExtension
import SixVertexJams.ClosedBridgeInteriorSupport
import SixVertexJams.BridgeWholePathTightness

/-!
# Weakly ordered endpoint Brownian bridges
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

open SixVertexJams.Brownian

theorem bridgeEndpointComparison (n : ℕ) : BridgeEndpointComparison n := by
  cases n with
  | zero =>
    intro x y u v _ _
    let L := nonintersectingUnitBridgeLaw x y
    let R := nonintersectingUnitBridgeLaw u v
    refine ⟨L.prod R, ?_, ?_, ae_of_all _ fun _ i => Fin.elim0 i⟩
    · apply Subtype.ext
      change Measure.map Prod.fst ((L : Measure (BridgeFamily 0)).prod (R : Measure (BridgeFamily 0))) = L
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · apply Subtype.ext
      change Measure.map Prod.snd ((L : Measure (BridgeFamily 0)).prod (R : Measure (BridgeFamily 0))) = R
      rw [Measure.map_snd_prod, measure_univ, one_smul]
  | succ m =>
    exact nonintersectingUnitBridgeLaw_exists_orderedCoupling

theorem bridgeEndpointTightness {n : ℕ} (x y : closedChamber n) : BridgeEndpointTightness x y := by
  cases n with
  | zero =>
    intro xs ys _ _
    exact IsTightMeasureSet.of_compactSpace
  | succ m =>
    intro xs ys hx hy
    exact isTight_nonintersectingUnitBridgeLaw_of_tendsto_closed hx hy

/-- The nonintersecting law at possibly coincident endpoints in the increasing chamber. -/
def closedNonintersectingUnitBridgeLaw {n : ℕ} (x y : closedChamber n) :
    ProbabilityMeasure (BridgeFamily n) :=
  closedNonintersectingUnitBridgeLawOfTightness (bridgeEndpointComparison n) (bridgeEndpointTightness x y)

theorem tendsto_nonintersectingUnitBridgeLaw_of_tendsto_closed {n : ℕ}
    {x y : closedChamber n} {xs ys : ℕ → strictChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val)) :
    Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop
      (𝓝 (closedNonintersectingUnitBridgeLaw x y)) :=
  tendsto_closedNonintersectingUnitBridgeLawOfTightness (bridgeEndpointComparison n)
    (bridgeEndpointTightness x y) hx hy

theorem continuous_closedNonintersectingUnitBridgeLaw {n : ℕ} :
    Continuous (fun z : closedChamber n × closedChamber n => closedNonintersectingUnitBridgeLaw z.1 z.2) :=
  continuous_closedNonintersectingUnitBridgeLawOfTightness (bridgeEndpointComparison n)
    fun x y => bridgeEndpointTightness x y

theorem closedNonintersectingUnitBridgeLaw_eq_of_strict {n : ℕ} (x y : strictChamber n) :
    closedNonintersectingUnitBridgeLaw ⟨x.val, x.property.monotone⟩ ⟨y.val, y.property.monotone⟩ =
      nonintersectingUnitBridgeLaw x y :=
  closedNonintersectingUnitBridgeLawOfTightness_eq_of_strict (bridgeEndpointComparison n) x y
    (bridgeEndpointTightness _ _)

theorem closedNonintersectingUnitBridgeLaw_strictInterior_ae {n : ℕ} (x y : closedChamber n) :
    ∀ᵐ p ∂(closedNonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n)), ∀ t : UnitTime,
      unitTimeZero < t → t < unitTimeOne → StrictMono (fun i => p i t) :=
  ae_strictInterior_of_closedBridgeLimit (tendsto_strictBridgeEndpointApprox x)
    (tendsto_strictBridgeEndpointApprox y)
    (tendsto_nonintersectingUnitBridgeLaw_of_tendsto_closed (tendsto_strictBridgeEndpointApprox x)
      (tendsto_strictBridgeEndpointApprox y))

theorem closedNonintersectingUnitBridgeLaw_endpoints_ae {n : ℕ} (x y : closedChamber n) :
    ∀ᵐ p ∂(closedNonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n)),
      observeBridgeFamily unitTimeZero p = x.val ∧ observeBridgeFamily unitTimeOne p = y.val :=
  ae_endpoints_of_closedBridgeLimit (tendsto_strictBridgeEndpointApprox x)
    (tendsto_strictBridgeEndpointApprox y)
    (tendsto_nonintersectingUnitBridgeLaw_of_tendsto_closed (tendsto_strictBridgeEndpointApprox x)
      (tendsto_strictBridgeEndpointApprox y))

end

end SixVertexJams.Dyson
