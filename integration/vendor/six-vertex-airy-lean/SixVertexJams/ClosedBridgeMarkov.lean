import SixVertexJams.ClosedBrownianBridge
import SixVertexJams.ConditionedBridgeMarkov
import SixVertexJams.GaussianSpectralMoments

/-!
# The Brownian bridge cut identity at coincident endpoints
-/

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory Brownian
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

/-- The continuous map returning the increasing rearrangement of a vector. -/
def orderedVector {n : ℕ} (x : Fin n → ℝ) : closedChamber n :=
  ⟨finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x)),
    monotone_finiteIncreasingEigenvalues _⟩

theorem orderedVector_eq_of_monotone {n : ℕ} (x : Fin n → ℝ) (h : Monotone x) :
    orderedVector x = ⟨x, h⟩ := by
  apply Subtype.ext
  symm
  apply finiteIncreasingEigenvalues_eq_of_prod_eq _ _ h
  rw [hermitianOfCoordinates_diagonal, Matrix.charpoly_diagonal]

theorem continuous_orderedVector {n : ℕ} : Continuous (orderedVector (n := n)) := by
  have hD : Continuous (diagonalHermitianCoordinates (n := n)) := by
    apply continuous_pi
    intro k
    cases k
    · exact continuous_apply _
    · exact continuous_const
  apply Continuous.subtype_mk
  exact continuous_finiteIncreasingEigenvalues.comp (continuous_hermitianOfCoordinates.comp hD)

def closedSegmentKernel {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    ProbabilityMeasure (BridgeFamily n) :=
  (closedNonintersectingUnitBridgeLaw
    (orderedVector (segmentEndpointNormalizer (Real.sqrt d) o))
    (orderedVector (segmentRightEndpointNormalizer (Real.sqrt d) o))).map
    (scaleBridgeFamily (Real.sqrt d))

theorem continuous_closedSegmentKernel {n : ℕ} (d : ℝ) : Continuous (closedSegmentKernel (n := n) d) := by
  have h₁ : Continuous (segmentEndpointNormalizer (n := n) (Real.sqrt d)) := by
    apply continuous_pi
    intro i
    exact ((continuous_eval_const unitTimeOne).comp (continuous_fst.comp (continuous_apply i))).div_const _
  have h₂ : Continuous (segmentRightEndpointNormalizer (n := n) (Real.sqrt d)) := by
    apply continuous_pi
    intro i
    exact ((continuous_eval_const unitTimeZero).comp (continuous_snd.comp (continuous_apply i))).div_const _
  exact (ProbabilityMeasure.continuous_map (continuous_scaleBridgeFamily (Real.sqrt d))).comp
    (continuous_closedNonintersectingUnitBridgeLaw.comp
      ((continuous_orderedVector.comp h₁).prodMk (continuous_orderedVector.comp h₂)))

theorem closedSegmentKernel_eq_segmentNonintersecting {n : ℕ} {d : ℝ} (hd : 0 < d)
    {o : ExteriorBridgeFamily n} (ho : o ∈ strictlyOrderedExterior n) :
    (closedSegmentKernel d o : Measure (BridgeFamily n)) = segmentNonintersectingBridgeMeasure d o := by
  let c := Real.sqrt d
  have hc := Real.sqrt_pos.mpr hd
  obtain ⟨h₁, h₂⟩ := exterior_endpoints_strict ho
  let x : strictChamber n := ⟨segmentEndpointNormalizer c o, fun _ _ h => div_lt_div_of_pos_right (h₁ h) hc⟩
  let y : strictChamber n := ⟨segmentRightEndpointNormalizer c o, fun _ _ h => div_lt_div_of_pos_right (h₂ h) hc⟩
  have hX : orderedVector (segmentEndpointNormalizer c o) = ⟨x.val, x.prop.monotone⟩ :=
    orderedVector_eq_of_monotone _ x.prop.monotone
  have hY : orderedVector (segmentRightEndpointNormalizer c o) = ⟨y.val, y.prop.monotone⟩ :=
    orderedVector_eq_of_monotone _ y.prop.monotone
  unfold closedSegmentKernel
  change ((closedNonintersectingUnitBridgeLaw (orderedVector (segmentEndpointNormalizer c o))
    (orderedVector (segmentRightEndpointNormalizer c o)) : Measure (BridgeFamily n)).map
      (scaleBridgeFamily c)) = _
  rw [hX, hY, closedNonintersectingUnitBridgeLaw_eq_of_strict,
    segmentNonintersectingBridgeMeasure_map_scale hd]
  rfl

private theorem ae_strictlyOrdered_exterior {n : ℕ} {x y : Fin n → ℝ} (a b : UnitTime) (hab : a < b) :
    ∀ᵐ p ∂nonintersectingUnitBridgeMeasure x y,
      bridgeFamilyExterior a b p ∈ strictlyOrderedExterior n := by
  unfold nonintersectingUnitBridgeMeasure
  apply Measure.ae_smul_measure _ _
  filter_upwards [ae_restrict_mem (μ := independentUnitBridges x y)
    (isOpen_strictlyOrderedBridges n).measurableSet] with p hp
  exact ((strictlyOrderedBridges_iff_cut hab).mp hp).1

private def kernelExpectation {Ω X : Type*} [TopologicalSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Q : Ω → ProbabilityMeasure X) (hQ : Continuous Q)
    (g : X →ᵇ ℝ) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun o => ∫ f, g f ∂(Q o : Measure X))
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hQ)
    ‖g‖ (fun o => by
      have h := norm_integral_le_of_norm_le_const (μ := (Q o : Measure X)) (C := ‖g‖)
        (ae_of_all _ fun f => g.norm_coe_le_norm f)
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using h)

private theorem kernelExpectation_apply {Ω X : Type*} [TopologicalSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Q : Ω → ProbabilityMeasure X) (hQ : Continuous Q)
    (g : X →ᵇ ℝ) (o : Ω) : kernelExpectation Q hQ g o = ∫ f, g f ∂(Q o : Measure X) := rfl

private theorem integral_strictBridge_product_cut {n : ℕ}
    (x y : strictChamber n) {a b : UnitTime} (hab : a < b)
    (ψ : ExteriorBridgeFamily n →ᵇ ℝ) (g : BridgeFamily n →ᵇ ℝ)
    (hψ : ∀ o, 0 ≤ ψ o) (hg : ∀ f, 0 ≤ g f) :
    (∫ p, ψ (bridgeFamilyExterior a b p) * g (bridgeFamilyInterior a b hab.le p)
      ∂(nonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n))) =
    (∫ p, ψ (bridgeFamilyExterior a b p) *
      (∫ f, g f ∂(closedSegmentKernel ((b : ℝ) - a) (bridgeFamilyExterior a b p) :
        Measure (BridgeFamily n)))
      ∂(nonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n))) := by
  let O : C(BridgeFamily n, ExteriorBridgeFamily n) :=
    ⟨bridgeFamilyExterior a b, continuous_bridgeFamilyExterior a b⟩
  let T : C(BridgeFamily n, BridgeFamily n) :=
    ⟨bridgeFamilyInterior a b hab.le, continuous_bridgeFamilyInterior a b hab.le⟩
  let ν := nonintersectingUnitBridgeLaw x y
  let d := (b : ℝ) - a
  have hd : 0 < d := sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab)
  let Q := closedSegmentKernel (n := n) d
  let h := kernelExpectation Q (continuous_closedSegmentKernel d) g
  let L := ψ.compContinuous O * g.compContinuous T
  let R := ψ.compContinuous O * h.compContinuous O
  have hL (p : BridgeFamily n) : 0 ≤ L p := mul_nonneg (hψ _) (hg _)
  have hR (p : BridgeFamily n) : 0 ≤ R p :=
    mul_nonneg (hψ _) (integral_nonneg hg)
  change (∫ p, L p ∂(ν : Measure (BridgeFamily n))) =
    ∫ p, R p ∂(ν : Measure (BridgeFamily n))
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hL) (integral_nonneg hR)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (L.integrable _) (ae_of_all _ hL),
    ofReal_integral_eq_lintegral_ofReal (R.integrable _) (ae_of_all _ hR)]
  let G (p : ExteriorBridgeFamily n × BridgeFamily n) := ENNReal.ofReal (ψ p.1 * g p.2)
  have hG : Measurable G :=
    ENNReal.continuous_ofReal.measurable.comp ((ψ.continuous.comp continuous_fst).mul
      (g.continuous.comp continuous_snd)).measurable
  have he := nonintersectingUnitBridge_markov_cut x.val y.val hab G hG
  change (∫⁻ p, ENNReal.ofReal (L p) ∂(ν : Measure (BridgeFamily n))) = _ at he
  rw [he, lintegral_map (measurable_lintegral_segmentNonintersecting d G hG) (continuous_bridgeFamilyExterior a b).measurable]
  apply lintegral_congr_ae
  filter_upwards [ae_strictlyOrdered_exterior (x := x.val) (y := y.val) a b hab] with p hp
  have hp' : O p ∈ strictlyOrderedExterior n := hp
  change (∫⁻ f, ENNReal.ofReal (ψ (O p) * g f) ∂segmentNonintersectingBridgeMeasure d (O p)) =
    ENNReal.ofReal (ψ (O p) * ∫ f, g f ∂(Q (O p) : Measure (BridgeFamily n)))
  rw [← closedSegmentKernel_eq_segmentNonintersecting hd hp', ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((g.integrable _).const_mul _) (ae_of_all _ fun f =>
      mul_nonneg (hψ _) (hg f))]

/-- The exact integrated conditional-law identity also holds for weakly
ordered endpoints. Both sides are continuous bounded tests of the full
path, using the weakly continuous closed-chamber segment law. -/
theorem integral_closedBridge_product_cut {n : ℕ}
    (x y : closedChamber n) {a b : UnitTime} (hab : a < b)
    (ψ : ExteriorBridgeFamily n →ᵇ ℝ) (g : BridgeFamily n →ᵇ ℝ)
    (hψ : ∀ o, 0 ≤ ψ o) (hg : ∀ f, 0 ≤ g f) :
    (∫ p, ψ (bridgeFamilyExterior a b p) * g (bridgeFamilyInterior a b hab.le p)
      ∂(closedNonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n))) =
    (∫ p, ψ (bridgeFamilyExterior a b p) *
      (∫ f, g f ∂(closedSegmentKernel ((b : ℝ) - a) (bridgeFamilyExterior a b p) :
        Measure (BridgeFamily n)))
      ∂(closedNonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n))) := by
  let O : C(BridgeFamily n, ExteriorBridgeFamily n) :=
    ⟨bridgeFamilyExterior a b, continuous_bridgeFamilyExterior a b⟩
  let T : C(BridgeFamily n, BridgeFamily n) :=
    ⟨bridgeFamilyInterior a b hab.le, continuous_bridgeFamilyInterior a b hab.le⟩
  let Q := closedSegmentKernel (n := n) ((b : ℝ) - a)
  let h := kernelExpectation Q (continuous_closedSegmentKernel _) g
  let L := ψ.compContinuous O * g.compContinuous T
  let R := ψ.compContinuous O * h.compContinuous O
  let νs (k : ℕ) := nonintersectingUnitBridgeLaw (strictBridgeEndpointApprox x k) (strictBridgeEndpointApprox y k)
  let ν := closedNonintersectingUnitBridgeLaw x y
  have hWeak : Tendsto νs atTop (𝓝 ν) :=
    tendsto_nonintersectingUnitBridgeLaw_of_tendsto_closed
      (tendsto_strictBridgeEndpointApprox x) (tendsto_strictBridgeEndpointApprox y)
  have hL := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak L
  have hR := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak R
  have hEq (k : ℕ) : (∫ p, L p ∂(νs k : Measure (BridgeFamily n))) =
      ∫ p, R p ∂(νs k : Measure (BridgeFamily n)) :=
    integral_strictBridge_product_cut _ _ hab ψ g hψ hg
  exact tendsto_nhds_unique hL (hR.congr fun k => (hEq k).symm)

/-- A closed-chamber bridge's one-time law at a rational interior time. -/
theorem closedNonintersectingUnitBridgeLaw_map_rationalTime {n : ℕ} (a b : ℕ)
    (x y : closedChamber n) :
    (closedNonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n)).map
      (observeBridgeFamily (rationalBridgeTime a b)) =
    dysonBridgeMarginalMeasure (rationalBridgeTime a b) (1 - (rationalBridgeTime a b : ℝ)) x y := by
  have hC := continuous_observeBridgeFamily (n := n) (rationalBridgeTime a b)
  have hX := tendsto_strictBridgeEndpointApprox x
  have hY := tendsto_strictBridgeEndpointApprox y
  have hPath := tendsto_nonintersectingUnitBridgeLaw_of_tendsto_closed hX hY
  have hMap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPath hC
  have hSnap := tendsto_rationalBridgeSnapshotLaw a b hX hY
  have hEq : (closedNonintersectingUnitBridgeLaw x y).map (observeBridgeFamily (rationalBridgeTime a b)) =
      dysonBridgeMarginalLaw (rationalBridgeTime_pos a b)
        (sub_pos.mpr (rationalBridgeTime_lt_one a b)) x y := tendsto_nhds_unique hMap hSnap
  exact congrArg (fun μ : ProbabilityMeasure (Fin n → ℝ) => (μ : Measure (Fin n → ℝ))) hEq

end

end SixVertexJams.Dyson
