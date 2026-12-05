module

public import HalfSpaceKPZ.Probability.BrownianSoftTwoWallDisintegration
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeMidpointReference
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # Independent Gaussian midpoint coordinates for the scalar two-wall law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

/-- The reference residual is independent of its midpoint Gaussian. -/
@[expose] def brownianTwoWallMidpointResidualLaw (σ : ℝ) (T : ℝ≥0)
    (p : BrownianSoftCompactTwoWallData T) : Measure C(ℝ≥0,ℝ) :=
  brownianPathLaw.map (brownianBridgeMidpointResidual T (p.1.1/σ) (p.1.2/σ))

instance instIsProbabilityMeasureBrownianTwoWallMidpointResidualLaw
    (σ : ℝ) (T : ℝ≥0) (p : BrownianSoftCompactTwoWallData T) :
    IsProbabilityMeasure (brownianTwoWallMidpointResidualLaw σ T p) := by
  unfold brownianTwoWallMidpointResidualLaw
  infer_instance

/-- Reconstruct the compact bridge from a residual and a scalar coordinate. -/
@[expose] def brownianTwoWallMidpointPath (σ : ℝ) (T : ℝ≥0) (z : C(ℝ≥0,ℝ) × ℝ) : C(Iic T,ℝ) :=
  scalarBridgeWindowRestrict T (brownianBridgeFromMidpoint σ T z)

theorem measurable_brownianTwoWallMidpointPath (σ : ℝ) (T : ℝ≥0) :
    Measurable (brownianTwoWallMidpointPath σ T) := (measurable_scalarBridgeWindowRestrict T).comp
      (measurable_brownianBridgeFromMidpoint σ T)

/-- The Gibbs weight of the reconstructed path with the original two walls. -/
@[expose] def brownianTwoWallMidpointWeight (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianSoftCompactTwoWallData T) (z : C(ℝ≥0,ℝ) × ℝ) : ℝ≥0∞ :=
  brownianSoftTwoWallWeight T H (p.1,scalarBridgeWindowExtend T p.2.1,scalarBridgeWindowExtend T p.2.2)
    (brownianBridgeFromMidpoint σ T z)

theorem measurable_brownianTwoWallMidpointWeight (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianSoftCompactTwoWallData T) : Measurable (brownianTwoWallMidpointWeight σ T H p) := by
  let P : BrownianSoftTwoWallData := (p.1,scalarBridgeWindowExtend T p.2.1,scalarBridgeWindowExtend T p.2.2)
  have m : Measurable (fun z : C(ℝ≥0,ℝ) × ℝ ↦ (P,brownianBridgeFromMidpoint σ T z)) :=
    (measurable_const : Measurable (fun _ : C(ℝ≥0,ℝ) × ℝ ↦ P)).prodMk (measurable_brownianBridgeFromMidpoint σ T)
  have h := (measurable_brownianSoftTwoWallWeight T H).comp m
  change Measurable (fun z : C(ℝ≥0,ℝ) × ℝ ↦ brownianSoftTwoWallWeight T H P
    (brownianBridgeFromMidpoint σ T z)) at h ⊢
  exact h

set_option maxHeartbeats 800000 in
/-- The exact compact scalar redraw is the weighted Gaussian midpoint
product, pushed forward by the bridge reconstruction. -/
theorem brownianSoftCompactTwoWallKernel_eq_midpoint (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (p : BrownianSoftCompactTwoWallData T) :
    let μ := (brownianTwoWallMidpointResidualLaw σ T p).prod (gaussianReal 0 (T/4))
    let W := brownianTwoWallMidpointWeight σ T H p
    brownianSoftCompactTwoWallKernel σ hT H p =
      (((μ.withDensity W) univ)⁻¹ • μ.withDensity W).map (brownianTwoWallMidpointPath σ T) := by
  let P : BrownianSoftTwoWallData := (p.1,scalarBridgeWindowExtend T p.2.1,scalarBridgeWindowExtend T p.2.2)
  let R := scaledBrownianBridgeReferenceMeasure σ T p.1.1 p.1.2
  let r := scalarBridgeWindowRestrict T
  let F := brownianTwoWallMidpointPath σ T
  let μ := (brownianTwoWallMidpointResidualLaw σ T p).prod (gaussianReal 0 (T/4))
  let W := brownianSoftTwoWallWeight T H P
  let Z := brownianTwoWallMidpointWeight σ T H p
  let G (q : C(Iic T,ℝ)) := brownianSoftTwoWallWeight T H P (scalarBridgeWindowExtend T q)
  have mr : Measurable r := measurable_scalarBridgeWindowRestrict T
  have mF : Measurable F := measurable_brownianTwoWallMidpointPath σ T
  have mW : Measurable W := (measurable_brownianSoftTwoWallWeight _ _).comp
    (measurable_const.prodMk measurable_id)
  have mG : Measurable G := mW.comp (measurable_scalarBridgeWindowExtend T)
  have hLocal (q : C(ℝ≥0,ℝ)) : G (r q) = W q := by
    change brownianSoftBridgeInteraction T H P.2.1 (scalarBridgeWindowExtend T (r q)) *
      brownianSoftBridgeInteraction T H (scalarBridgeWindowExtend T (r q)) P.2.2 =
      brownianSoftBridgeInteraction T H P.2.1 q * brownianSoftBridgeInteraction T H q P.2.2
    have h : EqOn (scalarBridgeWindowExtend T (r q)) q (Iic T) :=
      (brownianBridgeWindowExtend_restrict_eqOn T (fun _ : Fin 1 ↦ q) 0).symm
    rw [brownianSoftBridgeInteraction_eq_of_paths_eqOn H (fun _ _ ↦ rfl) h,
      brownianSoftBridgeInteraction_eq_of_paths_eqOn H h (fun _ _ ↦ rfl)]
  have hRef : R.map r = μ.map F := map_scaledBrownianBridgeReferenceMeasure_restrict_midpoint hT σ p.1.1 p.1.2
  have hMap : (R.withDensity W).map r = (μ.withDensity Z).map F := by
    have hZ (q) : G (F q) = Z q := hLocal (brownianBridgeFromMidpoint σ T q)
    exact (map_withDensity_comp_eq mr hRef mG hLocal).trans (map_withDensity_comp_eq mF rfl mG hZ).symm
  have hMass : (R.withDensity W) univ = (μ.withDensity Z) univ := by
    have h := congrArg (fun ν : Measure C(Iic T,ℝ) ↦ ν univ) hMap
    simpa only [Measure.map_apply mr MeasurableSet.univ,Measure.map_apply mF MeasurableSet.univ,preimage_univ] using h
  have hLaw : brownianSoftTwoWallKernel σ hT H P = ((R.withDensity W) univ)⁻¹ • R.withDensity W := by
    rw [brownianSoftTwoWallKernel_apply σ hT H P,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    let s := (∫⁻ q, W q ∂R)⁻¹
    change R.withDensity (s • W) = s • R.withDensity W
    exact withDensity_smul s mW
  change brownianSoftCompactTwoWallKernel σ hT H p = (((μ.withDensity Z) univ)⁻¹ • μ.withDensity Z).map F
  rw [brownianSoftCompactTwoWallKernel_apply σ hT H p]
  change (brownianSoftTwoWallKernel σ hT H P).map r = _
  rw [hLaw,Measure.map_smul _ mr.aemeasurable,hMass,hMap,Measure.map_smul _ mF.aemeasurable]

end HalfSpaceKPZ
