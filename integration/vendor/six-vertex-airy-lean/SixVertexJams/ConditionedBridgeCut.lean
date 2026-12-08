import AHPortCompat
import SixVertexJams.BrownianBridgeFamilyCut
import SixVertexJams.BrownianBridgeWall

/-!
# Conditional laws of interior nonintersecting Brownian bridges
-/

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

open SixVertexJams.Brownian

def scaleBridgeFamily {n : ℕ} (c : ℝ) (p : BridgeFamily n) : BridgeFamily n :=
  fun i => c • p i

theorem continuous_scaleBridgeFamily {n : ℕ} (c : ℝ) :
    Continuous (@scaleBridgeFamily n c) :=
  continuous_pi fun i => (continuous_apply i).const_smul c

def segmentEndpointNormalizer {n : ℕ} (c : ℝ) (o : ExteriorBridgeFamily n) :
    Fin n → ℝ := fun i => exteriorLeftEndpoint o i / c

def segmentRightEndpointNormalizer {n : ℕ} (c : ℝ) (o : ExteriorBridgeFamily n) :
    Fin n → ℝ := fun i => exteriorRightEndpoint o i / c

/-- The independent affine bridge law with the two endpoints read from the exterior. -/
def segmentIndependentBridgeMeasure {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    Measure (BridgeFamily n) :=
  (scaledCenteredBridgeFamily n d).map (reconstructBridgeInterior o)

/-- The same segment law conditioned to stay strictly in the chamber. -/
def segmentNonintersectingBridgeMeasure {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    Measure (BridgeFamily n) :=
  let μ := segmentIndependentBridgeMeasure d o
  (μ (strictlyOrderedBridges n))⁻¹ • μ.restrict (strictlyOrderedBridges n)

set_option maxHeartbeats 800000 in
private theorem measurable_reconstruct_fixed {n : ℕ} (o : ExteriorBridgeFamily n) :
    Measurable (reconstructBridgeInterior o) := by
  unfold reconstructBridgeInterior
  apply measurable_pi_lambda
  intro i
  exact measurable_const.add (measurable_pi_apply i)

instance {n : ℕ} (d : ℝ) (o : ExteriorBridgeFamily n) :
    IsProbabilityMeasure (segmentIndependentBridgeMeasure d o) :=
  Measure.isProbabilityMeasure_map (measurable_reconstruct_fixed o).aemeasurable

theorem segmentIndependentBridgeMeasure_map_scale {n : ℕ} {d : ℝ} (hd : 0 < d)
    (o : ExteriorBridgeFamily n) :
    segmentIndependentBridgeMeasure d o =
      (independentUnitBridges (segmentEndpointNormalizer (Real.sqrt d) o)
        (segmentRightEndpointNormalizer (Real.sqrt d) o)).map (scaleBridgeFamily (Real.sqrt d)) := by
  let c := Real.sqrt d
  let θ := brownianUnitBridgeMeasure.map (fun p : UnitPath => c • p)
  have hScale : Measurable (fun p : UnitPath => c • p) := (continuous_id.const_smul c).measurable
  haveI : IsProbabilityMeasure θ := Measure.isProbabilityMeasure_map hScale.aemeasurable
  have hb (i : Fin n) : Measurable (fun p : UnitPath =>
      unitChord (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i) + p) :=
    measurable_const.add measurable_id
  letI (i : Fin n) : IsProbabilityMeasure (θ.map (fun p =>
      unitChord (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i) + p)) :=
    Measure.isProbabilityMeasure_map (hb i).aemeasurable
  let u := segmentEndpointNormalizer c o
  let v := segmentRightEndpointNormalizer c o
  letI (i : Fin n) : IsProbabilityMeasure ((brownianUnitBridgeFromTo (u i) (v i)).map (fun p : UnitPath => c • p)) :=
    Measure.isProbabilityMeasure_map hScale.aemeasurable
  change (Measure.pi (fun _ : Fin n => θ)).map (fun p i =>
      unitChord (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i) + p i) =
    (Measure.pi (fun i => brownianUnitBridgeFromTo (u i) (v i))).map (fun p i => c • p i)
  rw [Measure.pi_map_pi (f := fun i => fun p => unitChord (exteriorLeftEndpoint o i)
      (exteriorRightEndpoint o i) + p) (fun i => (hb i).aemeasurable),
    Measure.pi_map_pi (f := fun _ : Fin n => fun p : UnitPath => c • p) (fun _ => hScale.aemeasurable)]
  congr 1
  funext i
  rw [show θ = brownianUnitBridgeMeasure.map (fun p : UnitPath => c • p) from rfl,
    Measure.map_map (hb i) hScale]
  exact affineUnitBridgeMeasure_eq_scaled (Real.sqrt_pos.mpr hd).ne' _ _

theorem scaleBridgeFamily_preimage_order {n : ℕ} {c : ℝ} (hc : 0 < c) :
    scaleBridgeFamily c ⁻¹' strictlyOrderedBridges n = strictlyOrderedBridges n := by
  ext p
  change (∀ (t : UnitTime) (i j : Fin n), i < j → c * p i t < c * p j t) ↔ _
  simp only [mul_lt_mul_iff_right₀ hc, strictlyOrderedBridges, mem_setOf_eq, StrictMono]

theorem segmentNonintersectingBridgeMeasure_map_scale {n : ℕ} {d : ℝ} (hd : 0 < d)
    (o : ExteriorBridgeFamily n) :
    segmentNonintersectingBridgeMeasure d o =
      (nonintersectingUnitBridgeMeasure (segmentEndpointNormalizer (Real.sqrt d) o)
        (segmentRightEndpointNormalizer (Real.sqrt d) o)).map (scaleBridgeFamily (Real.sqrt d)) := by
  let c := Real.sqrt d
  let u := segmentEndpointNormalizer c o
  let v := segmentRightEndpointNormalizer c o
  let μ := independentUnitBridges u v
  let S := @scaleBridgeFamily n c
  let A := strictlyOrderedBridges n
  have hA := (isOpen_strictlyOrderedBridges n).measurableSet
  have hS : Measurable S := (continuous_scaleBridgeFamily c).measurable
  have hPre : S ⁻¹' A = A := scaleBridgeFamily_preimage_order (Real.sqrt_pos.mpr hd)
  rw [segmentNonintersectingBridgeMeasure, segmentIndependentBridgeMeasure_map_scale hd,
    nonintersectingUnitBridgeMeasure]
  change ((μ.map S) A)⁻¹ • (μ.map S).restrict A = ((μ A)⁻¹ • μ.restrict A).map S
  rw [Measure.map_smul _ hS.aemeasurable, Measure.restrict_map hS hA, Measure.map_apply hS hA, hPre]

theorem segmentIndependentBridgeMeasure_acceptance_pos {n : ℕ} {d : ℝ} (hd : 0 < d)
    {o : ExteriorBridgeFamily n} (ho : o ∈ strictlyOrderedExterior n) :
    0 < segmentIndependentBridgeMeasure d o (strictlyOrderedBridges n) := by
  let c := Real.sqrt d
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  have ⟨hu, hv⟩ := exterior_endpoints_strict ho
  have hu' : StrictMono (segmentEndpointNormalizer c o) := fun _ _ h => div_lt_div_of_pos_right (hu h) hc
  have hv' : StrictMono (segmentRightEndpointNormalizer c o) := fun _ _ h => div_lt_div_of_pos_right (hv h) hc
  rw [segmentIndependentBridgeMeasure_map_scale hd, Measure.map_apply (continuous_scaleBridgeFamily _).measurable
    (isOpen_strictlyOrderedBridges n).measurableSet, scaleBridgeFamily_preimage_order hc]
  exact independentUnitBridges_nonintersection_pos hu' hv'

theorem segmentNonintersectingBridgeMeasure_isProbabilityMeasure {n : ℕ} {d : ℝ} (hd : 0 < d)
    {o : ExteriorBridgeFamily n} (ho : o ∈ strictlyOrderedExterior n) :
    IsProbabilityMeasure (segmentNonintersectingBridgeMeasure d o) := by
  constructor
  rw [segmentNonintersectingBridgeMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (segmentIndependentBridgeMeasure_acceptance_pos hd ho).ne' (measure_ne_top _ _)

private theorem measurable_indicator_reconstruct {n : ℕ}
    (G : ExteriorBridgeFamily n × BridgeFamily n → ℝ≥0∞) (hG : Measurable G) :
    Measurable (fun z : ExteriorBridgeFamily n × BridgeFamily n =>
      (strictlyOrderedBridges n).indicator (fun f => G (z.1, f))
        (reconstructBridgeInterior z.1 z.2)) := by
  let A := strictlyOrderedBridges n
  let R (z : ExteriorBridgeFamily n × BridgeFamily n) := reconstructBridgeInterior z.1 z.2
  have hA := (isOpen_strictlyOrderedBridges n).measurableSet
  have hR : Measurable R := continuous_reconstructBridgeInterior.measurable
  have he : (fun z : ExteriorBridgeFamily n × BridgeFamily n =>
        A.indicator (fun f => G (z.1, f)) (R z)) =
      (R ⁻¹' A).indicator (fun z => G (z.1, R z)) := by
    funext z
    rfl
  rw [he]
  exact (hG.comp (measurable_fst.prodMk hR)).indicator (hR hA)

/-- Cutting the conditioned path gives an integral of independent segment
bridges with the nonintersection constraint applied separately to the middle. -/
theorem lintegral_nonintersectingUnitBridgeMeasure_cut {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b)
    (G : ExteriorBridgeFamily n × BridgeFamily n → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p, G (bridgeFamilyExterior a b p, bridgeFamilyInterior a b hab.le p) ∂
      nonintersectingUnitBridgeMeasure x y) =
      ((independentUnitBridges x y) (strictlyOrderedBridges n))⁻¹ *
        (∫⁻ o in strictlyOrderedExterior n,
          ∫⁻ f in strictlyOrderedBridges n, G (o, f) ∂segmentIndependentBridgeMeasure ((b : ℝ) - a) o
            ∂(independentUnitBridges x y).map (bridgeFamilyExterior a b)) := by
  let A := strictlyOrderedBridges n
  let E := strictlyOrderedExterior n
  let O := @bridgeFamilyExterior n a b
  let R := @bridgeFamilyResidual n a b hab.le
  let I := @bridgeFamilyInterior n a b hab.le
  let μ := independentUnitBridges x y
  let ν := μ.map O
  let θ := scaledCenteredBridgeFamily n ((b : ℝ) - a)
  let C (p : BridgeFamily n) := (O p, R p)
  let F (z : ExteriorBridgeFamily n × BridgeFamily n) :=
    E.indicator (fun o => A.indicator (fun f => G (o, f)) (reconstructBridgeInterior o z.2)) z.1
  have hA := (isOpen_strictlyOrderedBridges n).measurableSet
  have hE := (isOpen_strictlyOrderedExterior n).measurableSet
  have hC : Measurable C := (continuous_bridgeFamilyExterior a b).measurable.prodMk
    (continuous_bridgeFamilyResidual a b hab.le).measurable
  have hF : Measurable F := by
    have he : F = (Prod.fst ⁻¹' E).indicator (fun z : ExteriorBridgeFamily n × BridgeFamily n =>
          A.indicator (fun f => G (z.1, f)) (reconstructBridgeInterior z.1 z.2)) := rfl
    rw [he]
    exact (measurable_indicator_reconstruct G hG).indicator (measurable_fst hE)
  have he : A.indicator (fun p => G (O p, I p)) = F ∘ C := by
    funext p
    have hI : I p = reconstructBridgeInterior (O p) (R p) :=
      bridgeFamilyInterior_eq_reconstruct a b hab.le p
    have hOrd := strictlyOrderedBridges_iff_cut (p := p) hab
    change p ∈ A ↔ O p ∈ E ∧ I p ∈ A at hOrd
    change A.indicator (fun q => G (O q, I q)) p =
      E.indicator (fun o => A.indicator (fun f => G (o, f)) (reconstructBridgeInterior o (R p))) (O p)
    rw [hI] at hOrd
    by_cases h : O p ∈ E
    · by_cases hM : reconstructBridgeInterior (O p) (R p) ∈ A
      · rw [Set.indicator_of_mem (hOrd.mpr ⟨h, hM⟩), Set.indicator_of_mem h, Set.indicator_of_mem hM, hI]
      · rw [Set.indicator_of_notMem (fun hp => hM (hOrd.mp hp).2), Set.indicator_of_mem h,
          Set.indicator_of_notMem hM]
    · rw [Set.indicator_of_notMem (fun hp => h (hOrd.mp hp).1), Set.indicator_of_notMem h]
  change (∫⁻ p, G (O p, I p) ∂nonintersectingUnitBridgeMeasure x y) =
    (μ A)⁻¹ * (∫⁻ o in E, ∫⁻ f in A, G (o, f) ∂segmentIndependentBridgeMeasure ((b : ℝ) - a) o ∂ν)
  rw [nonintersectingUnitBridgeMeasure, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator hA, he]
  change (μ A)⁻¹ * (∫⁻ p, F (C p) ∂μ) = _
  rw [← lintegral_map hF hC]
  change (μ A)⁻¹ * (∫⁻ z, F z ∂μ.map C) = _
  rw [show μ.map C = ν.prod θ from independentUnitBridges_cut_law x y a b hab.le,
    lintegral_prod F hF.aemeasurable, ← lintegral_indicator hE]
  congr 1
  apply lintegral_congr
  intro o
  change (∫⁻ r, F (o, r) ∂θ) = E.indicator (fun o =>
    ∫⁻ f in A, G (o, f) ∂segmentIndependentBridgeMeasure ((b : ℝ) - a) o) o
  by_cases ho : o ∈ E
  · have ho' : ∀ r, F (o, r) = A.indicator (fun f => G (o, f)) (reconstructBridgeInterior o r) :=
      fun r => Set.indicator_of_mem ho _
    simp only [ho', Set.indicator_of_mem ho]
    have hGi : Measurable (A.indicator (fun f => G (o, f))) :=
      (hG.comp (measurable_const.prodMk measurable_id)).indicator hA
    rw [← lintegral_map hGi (measurable_reconstruct_fixed o), lintegral_indicator hA]
    rfl
  · have ho' : ∀ r, F (o, r) = 0 := fun r => Set.indicator_of_notMem ho _
    simp only [ho', Set.indicator_of_notMem ho, lintegral_zero]

end

end SixVertexJams.Dyson
