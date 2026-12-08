import SixVertexJams.ClosedBridgeMarkov
import SixVertexJams.DysonMotionScaling
import SixVertexJams.BrownianBridgeOneStep

/-!
# The Dyson transition of the bridge pinned to zero
-/

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory Brownian
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

/-- The portion of the path up to time `s`, reparametrized on the unit interval. -/
def bridgeFamilyLeft {n : ℕ} (s : UnitTime) (p : BridgeFamily n) : BridgeFamily n :=
  fun i => bridgePrefix s (p i)

theorem continuous_bridgeFamilyLeft {n : ℕ} (s : UnitTime) :
    Continuous (bridgeFamilyLeft (n := n) s) :=
  continuous_pi fun i => (continuous_bridgePrefix s).comp (continuous_apply i)

/-- The closed bridge from zero to zero. -/
def zeroClosedBridgeLaw (n : ℕ) : ProbabilityMeasure (BridgeFamily n) :=
  closedNonintersectingUnitBridgeLaw (zeroChamberPoint n) (zeroChamberPoint n)

theorem ae_monotone_observeBridgeFamily_zeroClosed {n : ℕ} (s : UnitTime) :
    ∀ᵐ p ∂(zeroClosedBridgeLaw n : Measure (BridgeFamily n)), Monotone (observeBridgeFamily s p) := by
  filter_upwards [closedNonintersectingUnitBridgeLaw_endpoints_ae (zeroChamberPoint n) (zeroChamberPoint n),
    closedNonintersectingUnitBridgeLaw_strictInterior_ae (zeroChamberPoint n) (zeroChamberPoint n)]
    with p hp hInterior
  rcases lt_or_eq_of_le s.property.1 with hs | hs
  · rcases lt_or_eq_of_le s.property.2 with ht | ht
    · exact (hInterior s hs ht).monotone
    · have he : s = unitTimeOne := Subtype.ext ht
      rw [he, hp.2]
      exact (zeroChamberPoint n).prop
  · have he : s = unitTimeZero := Subtype.ext hs.symm
    rw [he, hp.1]
    exact (zeroChamberPoint n).prop

private theorem closedSegmentKernel_map_suffix {n : ℕ} {s t : UnitTime} (hst : s < t)
    (ht : (t : ℝ) < 1) (a b : ℕ)
    (hr : (rationalBridgeTime a b : ℝ) = ((t : ℝ) - s) / (1 - (s : ℝ)))
    (p : BridgeFamily n) (hOrder : Monotone (observeBridgeFamily s p))
    (hEnd : observeBridgeFamily unitTimeOne p = (zeroChamberPoint n).val) :
    (closedSegmentKernel (1 - (s : ℝ)) (bridgeFamilyExterior s unitTimeOne p) :
      Measure (BridgeFamily n)).map (observeBridgeFamily (rationalBridgeTime a b)) =
    dysonMotionMeasure (bridgeOneStepVariance s t)
      (scaleChamberPoint (bridgeOneStepScale s t)
        (div_nonneg (sub_pos.mpr ht).le (sub_pos.mpr ((show (s : ℝ) < (t : ℝ) from hst).trans ht)).le)
        (orderedVector (observeBridgeFamily s p))) := by
  let x : closedChamber n := ⟨observeBridgeFamily s p, hOrder⟩
  let c := Real.sqrt (1 - (s : ℝ))
  let o := bridgeFamilyExterior s unitTimeOne p
  let x' := scaleChamberPoint c⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)) x
  have hX : orderedVector (segmentEndpointNormalizer c o) = x' := by
    have hv : segmentEndpointNormalizer c o = x'.val := by
      funext i
      change exteriorLeftEndpoint o i / c = c⁻¹ * p i s
      have he : exteriorLeftEndpoint o i = p i s := by
        change p i (bridgeCutTime unitTimeZero s _ unitTimeOne) = p i s
        exact congrArg (p i) (bridgeCutTime_one unitTimeZero s s.2.1)
      rw [he, div_eq_mul_inv, mul_comm]
    rw [hv]
    exact orderedVector_eq_of_monotone _ x'.prop
  have hY : orderedVector (segmentRightEndpointNormalizer c o) = zeroChamberPoint n := by
    have hv : segmentRightEndpointNormalizer c o = (zeroChamberPoint n).val := by
      funext i
      change exteriorRightEndpoint o i / c = 0
      have he : exteriorRightEndpoint o i = p i unitTimeOne := by
        change p i (bridgeCutTime unitTimeOne unitTimeOne _ unitTimeZero) = p i unitTimeOne
        exact congrArg (p i) (bridgeCutTime_zero unitTimeOne unitTimeOne le_rfl)
      rw [he, show p i unitTimeOne = 0 from congrFun hEnd i, zero_div]
    rw [hv]
    exact orderedVector_eq_of_monotone _ (zeroChamberPoint n).prop
  have hx : orderedVector (observeBridgeFamily s p) = x := orderedVector_eq_of_monotone _ hOrder
  have hq : 1 - (rationalBridgeTime a b : ℝ) = (1 - (t : ℝ)) / (1 - (s : ℝ)) := by
    rw [hr]
    have h : 1 - (s : ℝ) ≠ 0 := (sub_pos.mpr ((show (s : ℝ) < (t : ℝ) from hst).trans ht)).ne'
    field_simp
    ring
  let T := observeBridgeFamily (n := n) (rationalBridgeTime a b)
  let S (z : Fin n → ℝ) (i : Fin n) := c * z i
  have hT : Measurable T := (continuous_observeBridgeFamily _).measurable
  have hS : Measurable S := (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  have hTS : T ∘ scaleBridgeFamily c = S ∘ T := by
    funext f i
    rfl
  change (((closedNonintersectingUnitBridgeLaw (orderedVector (segmentEndpointNormalizer c o))
    (orderedVector (segmentRightEndpointNormalizer c o)) : Measure (BridgeFamily n)).map
    (scaleBridgeFamily c)).map T) = _
  rw [hX, hY, Measure.map_map hT (continuous_scaleBridgeFamily c).measurable, hTS,
    ← Measure.map_map hS hT, closedNonintersectingUnitBridgeLaw_map_rationalTime, hq, hr, hx]
  exact dysonBridgeMarginalMeasure_suffix_map_eq_motion (show (s : ℝ) < (t : ℝ) from hst) ht x

/-- The integrated transition identity at a rational relative time in the
suffix of the bridge pinned to zero. -/
theorem integral_zeroBridge_product_suffix {n : ℕ} {s t : UnitTime} (hst : s < t)
    (ht : (t : ℝ) < 1) (a b : ℕ)
    (hr : (rationalBridgeTime a b : ℝ) = ((t : ℝ) - s) / (1 - (s : ℝ)))
    (ψ : BridgeFamily n →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ)
    (hψ : ∀ p, 0 ≤ ψ p) (hg : ∀ z, 0 ≤ g z) :
    (∫ p, ψ (bridgeFamilyLeft s p) * g (observeBridgeFamily t p)
      ∂(zeroClosedBridgeLaw n : Measure (BridgeFamily n))) =
    (∫ p, ψ (bridgeFamilyLeft s p) *
      (∫ z, g z ∂dysonMotionMeasure (bridgeOneStepVariance s t)
        (scaleChamberPoint (bridgeOneStepScale s t)
          (div_nonneg (sub_pos.mpr ht).le (sub_pos.mpr ((show (s : ℝ) < (t : ℝ) from hst).trans ht)).le)
          (orderedVector (observeBridgeFamily s p))))
      ∂(zeroClosedBridgeLaw n : Measure (BridgeFamily n))) := by
  have hs : s < unitTimeOne := hst.trans ht
  let P : C(ExteriorBridgeFamily n, BridgeFamily n) :=
    ⟨fun o i => (o i).1, continuous_pi fun i => continuous_fst.comp (continuous_apply i)⟩
  let T : C(BridgeFamily n, Fin n → ℝ) :=
    ⟨observeBridgeFamily (rationalBridgeTime a b), continuous_observeBridgeFamily _⟩
  have hTime : bridgeCutTime s unitTimeOne hs.le (rationalBridgeTime a b) = t := by
    apply Subtype.ext
    change (s : ℝ) + (1 - (s : ℝ)) * (rationalBridgeTime a b : ℝ) = (t : ℝ)
    rw [hr, mul_div_cancel₀ _ (sub_pos.mpr (show (s : ℝ) < 1 from hs)).ne']
    ring
  have hObs (p : BridgeFamily n) : T (bridgeFamilyInterior s unitTimeOne hs.le p) = observeBridgeFamily t p := by
    funext i
    change p i (bridgeCutTime s unitTimeOne hs.le (rationalBridgeTime a b)) = p i t
    rw [hTime]
  have hCut := integral_closedBridge_product_cut (zeroChamberPoint n) (zeroChamberPoint n)
    hs (ψ.compContinuous P) (g.compContinuous T) (fun _ => hψ _) (fun _ => hg _)
  simp only [BoundedContinuousFunction.compContinuous_apply, hObs] at hCut
  refine hCut.trans (integral_congr_ae ?_)
  filter_upwards [ae_monotone_observeBridgeFamily_zeroClosed s,
    closedNonintersectingUnitBridgeLaw_endpoints_ae (zeroChamberPoint n) (zeroChamberPoint n)] with p hOrder hP
  apply congrArg (fun m : ℝ => ψ (bridgeFamilyLeft s p) * m)
  have h := closedSegmentKernel_map_suffix hst ht a b hr p hOrder hP.2
  let ν : Measure (BridgeFamily n) := closedSegmentKernel (1 - (s : ℝ))
    (bridgeFamilyExterior s unitTimeOne p)
  change (∫ f, g (T f) ∂ν) = _
  rw [← h]
  exact (integral_map ((continuous_observeBridgeFamily (rationalBridgeTime a b)).measurable.aemeasurable)
    g.continuous.aestronglyMeasurable).symm

end

end SixVertexJams.Dyson
