module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAffineShift

/-! # Common affine invariance of the unnormalized soft bridge mass -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- Shift both endpoint vectors and the lower wall by a common affine path. -/
@[expose] def brownianCompactOneLowerAffineShift {m : ℕ} {T : ℝ≥0} (d e : ℝ)
    (p : BrownianCompactOneLowerParameters m T) : BrownianCompactOneLowerParameters m T :=
  ((fun i ↦ p.1.1 i+d,fun i ↦ p.1.2 i+d+e*(T:ℝ)),
    ⟨fun s ↦ p.2 s+d+e*(s.val:ℝ),by fun_prop⟩)

private theorem map_affine_scaledBrownianBridgeReferenceMeasure {σ : ℝ} (hσ : σ ≠ 0)
    {T : ℝ≥0} (hT : 0 < T) (a b d e : ℝ) :
    (scaledBrownianBridgeReferenceMeasure σ T a b).map (scaledAffineBridgePath 1 d e) =
      scaledBrownianBridgeReferenceMeasure σ T (a+d) (b+d+e*(T:ℝ)) := by
  have hMeas (x y : ℝ) : Measurable (scaledBrownianBridgePath σ T x y) := by
    rw [show scaledBrownianBridgePath σ T x y =
      (fun w : C(ℝ≥0,ℝ) ↦ σ • w) ∘ brownianBridgePath T (x/σ) (y/σ) from rfl]
    have mS : Measurable (fun w : C(ℝ≥0,ℝ) ↦ σ • w) :=
      ContinuousMap.measurable_iff_eval.mpr fun t ↦ (ContinuousMap.measurable_eval t).const_mul σ
    exact mS.comp (measurable_brownianBridgePath _ _ _)
  rw [scaledBrownianBridgeReferenceMeasure,scaledBrownianBridgeReferenceMeasure,
    Measure.map_map (measurable_scaledAffineBridgePath _ _ _) (hMeas _ _)]
  congr 1
  funext w
  ext t
  rw [Function.comp_apply,scaledAffineBridgePath_one_apply]
  change σ*bridge T (a/σ) (b/σ) (fun t w ↦ w t) t w+d+e*(t:ℝ) =
    σ*bridge T ((a+d)/σ) ((b+d+e*(T:ℝ))/σ) (fun t w ↦ w t) t w
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [bridge,centeredBridge]
  field_simp
  ring

private theorem map_affine_brownianCompactOneLowerReference {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {T : ℝ≥0} (hT : 0 < T) (d e : ℝ) (p : BrownianCompactOneLowerParameters m T) :
    (brownianCompactOneLowerReference m σ hT p).map (affineBrownianBridgeFamily (m+1) d e) =
      brownianCompactOneLowerReference m σ hT (brownianCompactOneLowerAffineShift d e p) := by
  rw [brownianCompactOneLowerReference_apply,brownianCompactOneLowerReference_apply,
    brownianBridgeFamilyReferenceKernel_apply_pi,brownianBridgeFamilyReferenceKernel_apply_pi]
  unfold affineBrownianBridgeFamily
  rw [Measure.pi_map_pi (fun _ ↦ (measurable_scaledAffineBridgePath _ _ _).aemeasurable)]
  congr 1
  funext i
  exact map_affine_scaledBrownianBridgeReferenceMeasure hσ hT _ _ d e

private theorem brownianSoftBridgeTopBlockWeight_compact_affine {m : ℕ} (T : ℝ≥0)
    (H : C(ℝ,ℝ)) (d e : ℝ) (p : BrownianCompactOneLowerParameters m T) (f : BrownianBridgeFamily (m+1)) :
    brownianSoftBridgeTopBlockWeight T H
        ((brownianCompactOneLowerBandParameters m T (brownianCompactOneLowerAffineShift d e p)).2.2.1,
          affineBrownianBridgeFamily (m+1) d e f) =
      brownianSoftBridgeTopBlockWeight T H ((brownianCompactOneLowerBandParameters m T p).2.2.1,f) := by
  simp only [brownianSoftBridgeTopBlockWeight,brownianSoftBridgeChainWeight_affine]
  congr 1
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  congr 3
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have hu : y.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hy.2
  simp only [brownianCompactOneLowerBandParameters,brownianCompactOneLowerAffineShift,
    brownianBridgeWindowExtend,ContinuousMap.comp_apply,ContinuousMap.coe_mk,min_eq_left hu,
    affineBrownianBridgeFamily,scaledAffineBridgePath_one_apply]
  congr 1
  ring

/-- The acceptance mass before normalization is exactly unchanged under a
common affine shift of the pinned endpoints and the lower obstacle. -/
theorem brownianSoftNearestLowerAcceptance_affine {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (d e : ℝ) (p : BrownianCompactOneLowerParameters m T) :
    brownianSoftNearestLowerAcceptance m σ hT H (brownianCompactOneLowerAffineShift d e p) =
      brownianSoftNearestLowerAcceptance m σ hT H p := by
  let p' := brownianCompactOneLowerAffineShift d e p
  let A := affineBrownianBridgeFamily (m+1) d e
  let W (q : BrownianCompactOneLowerParameters m T) (f : BrownianBridgeFamily (m+1)) :=
    brownianSoftBridgeTopBlockWeight T H ((brownianCompactOneLowerBandParameters m T q).2.2.1,f)
  have hW : Measurable (W p') :=
    (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
  rw [brownianSoftNearestLowerAcceptance_eq,brownianSoftNearestLowerAcceptance_eq]
  change (∫⁻ f, W p' f ∂brownianCompactOneLowerReference m σ hT p') =
    ∫⁻ f, W p f ∂brownianCompactOneLowerReference m σ hT p
  rw [← map_affine_brownianCompactOneLowerReference hσ hT d e p,
    lintegral_map hW (measurable_affineBrownianBridgeFamily _ _ _)]
  exact lintegral_congr (brownianSoftBridgeTopBlockWeight_compact_affine T H d e p)

end HalfSpaceKPZ
