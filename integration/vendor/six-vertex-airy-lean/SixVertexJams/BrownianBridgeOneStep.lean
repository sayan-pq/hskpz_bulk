import AHPortCompat
import SixVertexJams.BrownianBridgeCutLaw
import SixVertexJams.FiniteProductSplit

/-!
# Gaussian innovations of Brownian bridges

The residual at a later time is independent of the whole earlier
path. The scalar computation uses the suffix cut with endpoint at
time one, and finite independent pairs give the coordinate statement.
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

def bridgePrefix (s : UnitTime) (p : UnitPath) : UnitPath :=
  bridgeCutPath unitTimeZero s s.property.1 p

theorem continuous_bridgePrefix (s : UnitTime) : Continuous (bridgePrefix s) :=
  continuous_bridgeCutPath _ _ _

@[simp]
theorem bridgePrefix_one (s : UnitTime) (p : UnitPath) :
    bridgePrefix s p unitTimeOne = p s := by
  change p (bridgeCutTime unitTimeZero s _ unitTimeOne) = p s
  exact congrArg p (bridgeCutTime_one unitTimeZero s (by exact s.property.1))

/-- The normalized prefix time corresponding to an actual observation at or before the cut. -/
def bridgePrefixTime (s u : UnitTime) (hu : u ≤ s) : UnitTime :=
  ⟨(u : ℝ) / (s : ℝ), div_nonneg u.property.1 s.property.1, by
    rcases eq_or_lt_of_le s.property.1 with h | h
    · rw [← h, div_zero]
      norm_num
    · exact (div_le_one h).mpr hu⟩

theorem bridgePrefix_apply_recover (s u : UnitTime) (hu : u ≤ s) (p : UnitPath) :
    bridgePrefix s p (bridgePrefixTime s u hu) = p u := by
  change p (bridgeCutTime unitTimeZero s s.property.1 (bridgePrefixTime s u hu)) = p u
  congr 1
  apply Subtype.ext
  change 0 + ((s : ℝ) - 0) * ((u : ℝ) / (s : ℝ)) = (u : ℝ)
  simp only [sub_zero, zero_add]
  rcases eq_or_lt_of_le s.property.1 with h | h
  · have hu0 : (u : ℝ) = 0 := le_antisymm ((show (u : ℝ) ≤ (s : ℝ) from hu).trans h.ge) u.property.1
    simp [hu0]
  · field_simp [h.ne']

def bridgeOneStepScale (s t : UnitTime) : ℝ := (1 - (t : ℝ)) / (1 - (s : ℝ))

def bridgeOneStepVariance (s t : UnitTime) : ℝ :=
  ((t : ℝ) - (s : ℝ)) * (1 - (t : ℝ)) / (1 - (s : ℝ))

theorem bridgeOneStepVariance_nonneg {s t : UnitTime} (hst : s ≤ t) :
    0 ≤ bridgeOneStepVariance s t :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr t.property.2))
    (sub_nonneg.mpr s.property.2)

private def suffixTime (s t : UnitTime) (hst : s ≤ t) (hs : (s : ℝ) < 1) : UnitTime :=
  ⟨((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ)),
    div_nonneg (sub_nonneg.mpr hst) (sub_pos.mpr hs).le,
    (div_le_one (sub_pos.mpr hs)).mpr (sub_le_sub_right t.property.2 _)⟩

private theorem bridgeCutTime_suffixTime (s t : UnitTime) (hst : s ≤ t) (hs : (s : ℝ) < 1) :
    bridgeCutTime s unitTimeOne s.property.2 (suffixTime s t hst hs) = t := by
  apply Subtype.ext
  change (s : ℝ) + (1 - (s : ℝ)) * (((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ))) = t
  field_simp [sub_ne_zero.mpr hs.ne']
  ring

private theorem bridgeCutResidual_suffixTime (s t : UnitTime) (hst : s ≤ t) (hs : (s : ℝ) < 1)
    (p : UnitPath) (hp : p unitTimeOne = 0) :
    bridgeCutResidual s unitTimeOne s.property.2 p (suffixTime s t hst hs) =
      p t - bridgeOneStepScale s t * p s := by
  simp only [bridgeCutResidual, ContinuousMap.sub_apply, bridgeCutPath, ContinuousMap.comp_apply,
    bridgeCutTime_suffixTime, unitChord_apply, hp, zero_sub, bridgeOneStepScale]
  change _ - (p s + -p s * (((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ)))) = _
  field_simp [sub_ne_zero.mpr hs.ne']
  ring

private theorem scale_covariance_suffixTime (s t : UnitTime) (hst : s ≤ t) (hs : (s : ℝ) < 1) :
    (1 - (s : ℝ)) * bridgeCovariance (suffixTime s t hst hs) (suffixTime s t hst hs) =
      bridgeOneStepVariance s t := by
  simp only [bridgeCovariance, min_self, suffixTime, bridgeOneStepVariance]
  field_simp [sub_ne_zero.mpr hs.ne']
  ring

theorem brownianUnitBridge_prefix_innovation (s t : UnitTime) (hst : s ≤ t) (hs : (s : ℝ) < 1) :
    brownianUnitBridgeMeasure.map (fun p => (bridgePrefix s p, p t - bridgeOneStepScale s t * p s)) =
      (brownianUnitBridgeMeasure.map (bridgePrefix s)).prod
        (gaussianReal 0 (bridgeOneStepVariance s t).toNNReal) := by
  let u := suffixTime s t hst hs
  let O := bridgeCutExterior s unitTimeOne
  let R := bridgeCutResidual s unitTimeOne s.property.2
  let S (f : UnitPath) := Real.sqrt (1 - (s : ℝ)) • f
  let C (p : UnitPath) := (O p, R p)
  let E (f : UnitPath) := f u
  let F (p : (UnitPath × UnitPath) × UnitPath) := (p.1.1, E p.2)
  have hO : Measurable O := (continuous_bridgeCutExterior _ _).measurable
  have hR : Measurable R := (continuous_bridgeCutResidual _ _ _).measurable
  have hC : Measurable C := hO.prodMk hR
  have hE : Measurable E := (show Continuous E from continuous_eval_const (x := u)).measurable
  have hF : Measurable F := measurable_fst.prodMap hE
  have hCut := brownianUnitBridgeFromTo_cut_law s unitTimeOne s.property.2 0 0
  have h00 : brownianUnitBridgeFromTo 0 0 = brownianUnitBridgeMeasure := by
    have hChord : unitChord 0 0 = 0 := by
      ext v
      simp [unitChord_apply]
    simp [brownianUnitBridgeFromTo, hChord, Measure.map_id']
  rw [h00] at hCut
  change brownianUnitBridgeMeasure.map C =
      (brownianUnitBridgeMeasure.map O).prod (brownianUnitBridgeMeasure.map S) at hCut
  have h := congrArg (fun μ : Measure ((UnitPath × UnitPath) × UnitPath) => μ.map F) hCut
  change (brownianUnitBridgeMeasure.map C).map F =
    ((brownianUnitBridgeMeasure.map O).prod (brownianUnitBridgeMeasure.map S)).map (Prod.map Prod.fst E)
    at h
  rw [Measure.map_map hF hC, ← Measure.map_prod_map _ _ measurable_fst hE,
    Measure.map_map measurable_fst hO] at h
  change _ = (brownianUnitBridgeMeasure.map (bridgePrefix s)).prod
      ((brownianUnitBridgeMeasure.map S).map E) at h
  have hEVal : (brownianUnitBridgeMeasure.map S).map E =
      gaussianReal 0 (bridgeOneStepVariance s t).toNNReal := by
    let A : BridgeEvaluation (Fin 1) := ⟨fun _ => u, fun _ => 1⟩
    have hA : A.apply = E := by
      funext p
      simp [BridgeEvaluation.apply, A, E]
    have hCov : A.covariance A = bridgeCovariance u u := by
      simp [BridgeEvaluation.covariance, A]
    change (brownianUnitBridgeMeasure.map (fun f : UnitPath => Real.sqrt (1 - (s : ℝ)) • f)).map E = _
    rw [← hA, BridgeEvaluation.map_apply_scaled A (sub_nonneg.mpr s.property.2), hCov]
    rw [scale_covariance_suffixTime s t hst hs]
  rw [hEVal] at h
  rw [← h]
  apply Measure.map_congr
  filter_upwards [brownianUnitBridgeMeasure_endpoints_ae] with p hp
  exact Prod.ext rfl (bridgeCutResidual_suffixTime s t hst hs p hp.2).symm

theorem brownianUnitBridge_product_prefix_innovation {ι : Type*} [Fintype ι]
    (s t : UnitTime) (hst : s ≤ t) (hs : (s : ℝ) < 1) :
    (Measure.pi fun _ : ι => brownianUnitBridgeMeasure).map
        (fun p => ((fun i => bridgePrefix s (p i)), fun i => p i t - bridgeOneStepScale s t * p i s)) =
      (Measure.pi fun _ : ι => brownianUnitBridgeMeasure.map (bridgePrefix s)).prod
        (Measure.pi fun _ : ι => gaussianReal 0 (bridgeOneStepVariance s t).toNNReal) := by
  let α := bridgeOneStepScale s t
  let A (p : UnitPath) := (bridgePrefix s p, p t - α * p s)
  let B (p : ι → UnitPath × ℝ) := ((fun i => (p i).1), fun i => (p i).2)
  have hEval (u : UnitTime) : Continuous (fun p : UnitPath => p u) :=
    continuous_eval_const (x := u)
  have hA : Measurable A := (continuous_bridgePrefix s).measurable.prodMk
    ((hEval t).sub (continuous_const.mul (hEval s))).measurable
  have hB : Measurable B :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have hAp : Measurable (fun (p : ι → UnitPath) i => A (p i)) :=
    Measurable.of_eval fun i => hA.comp (measurable_pi_apply i)
  letI : IsProbabilityMeasure (brownianUnitBridgeMeasure.map (bridgePrefix s)) :=
    Measure.isProbabilityMeasure_map (continuous_bridgePrefix s).measurable.aemeasurable
  change (Measure.pi fun _ : ι => brownianUnitBridgeMeasure).map
      (B ∘ fun (p : ι → UnitPath) i => A (p i)) = _
  rw [← Measure.map_map hB hAp, Measure.pi_map_pi (fun _ => hA.aemeasurable)]
  change (Measure.pi fun _ : ι => brownianUnitBridgeMeasure.map
      (fun p => (bridgePrefix s p, p t - bridgeOneStepScale s t * p s))).map B = _
  rw [brownianUnitBridge_prefix_innovation s t hst hs]
  exact map_pi_prod_split _ _

end

end SixVertexJams.Brownian
