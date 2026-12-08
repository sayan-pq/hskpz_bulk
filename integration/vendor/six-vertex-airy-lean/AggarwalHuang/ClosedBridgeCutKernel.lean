import SixVertexJams.ClosedBridgeMarkov
import SixVertexJams.BoundedTensorMeasureExt
import AggarwalHuang.RecenteringNestedMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# A joint cut identity for a bridge with coalesced endpoints
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Set
open SixVertexJams Brownian Dyson
open scoped ENNReal Topology BoundedContinuousFunction ProbabilityTheory

noncomputable section

private theorem sFinite_of_finiteMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : SFinite μ := inferInstance

def strictSegmentKernel {n : ℕ} (d : ℝ) : Kernel (ExteriorBridgeFamily n) (BridgeFamily n) where
  toFun := segmentNonintersectingBridgeMeasure d
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have h := measurable_lintegral_segmentNonintersecting (n := n) d
      (fun p => S.indicator (fun _ => (1:ℝ≥0∞)) p.2)
      ((measurable_const.indicator hS).comp measurable_snd)
    simpa only [lintegral_indicator hS,setLIntegral_one] using h

instance {n : ℕ} (d : ℝ) : IsFiniteKernel (strictSegmentKernel (n := n) d) := by
  refine ⟨1,ENNReal.one_lt_top,fun o => ?_⟩
  exact normalizedRestriction_univ_le_one (segmentIndependentBridgeMeasure d o) (strictlyOrderedBridges n)

theorem closedSegmentKernel_eq_of_strict_endpoints {n : ℕ} {d : ℝ} (hd : 0 < d)
    {o : ExteriorBridgeFamily n}
    (hx : StrictMono (exteriorLeftEndpoint o)) (hy : StrictMono (exteriorRightEndpoint o)) :
    (closedSegmentKernel d o : Measure (BridgeFamily n)) = strictSegmentKernel d o := by
  let c := Real.sqrt d
  have hc := Real.sqrt_pos.mpr hd
  let x : strictChamber n := ⟨segmentEndpointNormalizer c o,fun _ _ h => div_lt_div_of_pos_right (hx h) hc⟩
  let y : strictChamber n := ⟨segmentRightEndpointNormalizer c o,fun _ _ h => div_lt_div_of_pos_right (hy h) hc⟩
  have hX : orderedVector (segmentEndpointNormalizer c o) = ⟨x.val,x.prop.monotone⟩ :=
    orderedVector_eq_of_monotone _ x.prop.monotone
  have hY : orderedVector (segmentRightEndpointNormalizer c o) = ⟨y.val,y.prop.monotone⟩ :=
    orderedVector_eq_of_monotone _ y.prop.monotone
  change ((closedNonintersectingUnitBridgeLaw (orderedVector (segmentEndpointNormalizer c o))
    (orderedVector (segmentRightEndpointNormalizer c o)) : Measure (BridgeFamily n)).map
      (scaleBridgeFamily c)) = segmentNonintersectingBridgeMeasure d o
  rw [hX,hY,closedNonintersectingUnitBridgeLaw_eq_of_strict,
    segmentNonintersectingBridgeMeasure_map_scale hd]
  rfl

/-- The full normalized-time interior, given both exterior pieces, has
the nonintersecting segment law even when the remote endpoints coincide. -/
theorem closedBridgeLaw_map_cut_eq_compProd {n : ℕ} (x y : closedChamber n)
    {a b : UnitTime} (hab : a < b) (ha : unitTimeZero < a) (hb : b < unitTimeOne) :
    let μ := (closedNonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n))
    μ.map (fun p => (bridgeFamilyExterior a b p,bridgeFamilyInterior a b hab.le p)) =
      (μ.map (bridgeFamilyExterior a b)) ⊗ₘ strictSegmentKernel ((b:ℝ)-a) := by
  let μ := (closedNonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n))
  let O := bridgeFamilyExterior (n := n) a b
  let P := bridgeFamilyInterior (n := n) a b hab.le
  let d := (b:ℝ)-a
  let κ := strictSegmentKernel (n := n) d
  let ν := μ.map O
  let Z : BridgeFamily n → ExteriorBridgeFamily n × BridgeFamily n := fun p => (O p,P p)
  have hO : Continuous O := continuous_bridgeFamilyExterior _ _
  have hP : Continuous P := continuous_bridgeFamilyInterior _ _ _
  have hZ : Measurable Z := (hO.prodMk hP).measurable
  have hd : 0 < d := sub_pos.mpr hab
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  letI : SFinite ν := sFinite_of_finiteMeasure ν
  letI : IsFiniteMeasure (μ.map Z) := Measure.isFiniteMeasure_map _ _
  change μ.map Z = ν ⊗ₘ κ
  apply measure_ext_of_nonneg_boundedContinuous_tensor
  intro ψ g hψ hg
  let F (z : ExteriorBridgeFamily n × BridgeFamily n) := ψ z.1*g z.2
  have hF : Measurable F := ((ψ.continuous.comp continuous_fst).mul
    (g.continuous.comp continuous_snd)).measurable
  have hFI : Integrable F (ν ⊗ₘ κ) :=
    (integrable_const (‖ψ‖*‖g‖)).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun z => by
        change ‖ψ z.1*g z.2‖ ≤ ‖ψ‖*‖g‖
        rw [norm_mul]
        exact mul_le_mul (ψ.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  change (∫ z,F z ∂μ.map Z) = ∫ z,F z ∂ν ⊗ₘ κ
  rw [integral_map hZ.aemeasurable hF.aestronglyMeasurable,Measure.integral_compProd hFI]
  let H (o : ExteriorBridgeFamily n) := ∫ z,F (o,z) ∂κ o
  have hH : Measurable H := (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  change (∫ p, ψ (O p)*g (P p) ∂μ) = ∫ y,H y ∂μ.map O
  rw [integral_map hO.measurable.aemeasurable hH.aestronglyMeasurable,
    integral_closedBridge_product_cut x y hab ψ g hψ hg]
  apply integral_congr_ae
  filter_upwards [closedNonintersectingUnitBridgeLaw_strictInterior_ae x y] with p hp
  have hLa : exteriorLeftEndpoint (O p) = fun i => p i a := by
    funext i
    change p i (bridgeCutTime unitTimeZero a _ unitTimeOne) = p i a
    exact congrArg (p i) (bridgeCutTime_one unitTimeZero a a.2.1)
  have hRb : exteriorRightEndpoint (O p) = fun i => p i b := by
    funext i
    change p i (bridgeCutTime b unitTimeOne _ unitTimeZero) = p i b
    exact congrArg (p i) (bridgeCutTime_zero b unitTimeOne b.2.2)
  have hL : StrictMono (exteriorLeftEndpoint (O p)) := by
    rw [hLa]
    exact hp a ha (hab.trans hb)
  have hR : StrictMono (exteriorRightEndpoint (O p)) := by
    rw [hRb]
    exact hp b (ha.trans hab) hb
  change ψ (O p)*(∫ f,g f ∂(closedSegmentKernel d (O p) : Measure (BridgeFamily n))) = H (O p)
  rw [closedSegmentKernel_eq_of_strict_endpoints hd hL hR]
  exact (integral_const_mul _ _).symm

end

end AggarwalHuang
