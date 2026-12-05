module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeHardLimit
public import HalfSpaceKPZ.Probability.BrownianBridgeGapSmallBall
public import HalfSpaceKPZ.Probability.WeightedKernelTightness
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Tightness and gap control from soft bridge acceptance -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

abbrev BrownianCompactOneLowerParameters (m : ℕ) (T : ℝ≥0) :=
  BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ)

/-- The full independent reference for compact endpoint and wall data. -/
def brownianCompactOneLowerReference (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (BrownianCompactOneLowerParameters m T) (BrownianBridgeFamily (m+1)) :=
  (brownianBridgeFamilyReferenceKernel σ hT).comap (brownianCompactOneLowerBandParameters m T)
    (continuous_brownianCompactOneLowerBandParameters m T).measurable

instance (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (brownianCompactOneLowerReference m σ hT) := by
  unfold brownianCompactOneLowerReference
  infer_instance

theorem brownianCompactOneLowerReference_apply (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianCompactOneLowerParameters m T) :
    brownianCompactOneLowerReference m σ hT p =
      brownianBridgeFamilyReferenceKernel σ hT (brownianCompactOneLowerBandParameters m T p) := by
  rw [brownianCompactOneLowerReference,Kernel.comap_apply]

private def topBlockSoftWeight (m : ℕ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters m T × BrownianBridgeFamily (m+1)) : ℝ≥0∞ :=
  brownianSoftBridgeTopBlockWeight T H ((brownianCompactOneLowerBandParameters m T p.1).2.2.1,p.2)

private theorem measurable_topBlockSoftWeight (m : ℕ) (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (topBlockSoftWeight m T H) :=
  (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    ((measurable_snd.snd.fst.comp ((continuous_brownianCompactOneLowerBandParameters m T).measurable.comp measurable_fst)).prodMk
      measurable_snd)

/-- The exact conditional soft acceptance before the bridge tilt is normalized. -/
def brownianSoftNearestLowerAcceptance (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters m T) : ℝ≥0∞ :=
  ∫⁻ f, topBlockSoftWeight m T H (p,f) ∂brownianCompactOneLowerReference m σ hT p

theorem brownianSoftNearestLowerAcceptance_eq (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters m T) :
    brownianSoftNearestLowerAcceptance m σ hT H p =
      ∫⁻ f, brownianSoftBridgeTopBlockWeight T H ((brownianCompactOneLowerBandParameters m T p).2.2.1,f)
        ∂brownianCompactOneLowerReference m σ hT p := by
  unfold brownianSoftNearestLowerAcceptance topBlockSoftWeight
  rfl

theorem measurable_brownianSoftNearestLowerAcceptance (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) :
    Measurable (brownianSoftNearestLowerAcceptance m σ hT H) :=
  (measurable_topBlockSoftWeight m T H).lintegral_kernel_prod_right'

theorem brownianSoftNearestLowerAcceptance_pos (m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters m T) : 0 < brownianSoftNearestLowerAcceptance m σ hT H p := by
  apply pos_iff_ne_zero.mpr
  intro hZ
  have mW : Measurable (fun f ↦ topBlockSoftWeight m T H (p,f)) :=
    (measurable_topBlockSoftWeight m T H).comp measurable_prodMk_left
  obtain ⟨f,hf⟩ := ((lintegral_eq_zero_iff mW).mp hZ).exists
  exact (brownianSoftBridgeTopBlockWeight_pos _ _ _).ne' hf

private theorem brownianSoftNearestLowerCompactKernel_eq_normalizedWeighted (m : ℕ) (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    brownianSoftNearestLowerCompactKernel m σ hT H =
      (normalizedWeightedKernel (brownianCompactOneLowerReference m σ hT) (topBlockSoftWeight m T H)).map
        (brownianBridgeWindowRestrict T) := by
  ext p S mS
  rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map m σ hT H hH,
    Kernel.map_apply _ (measurable_brownianBridgeWindowRestrict T),
    brownianSoftBridgeBandTopProbability_toMeasure m σ hT H hH,
    normalizedWeightedKernel_apply_eq_smul _ (measurable_topBlockSoftWeight m T H),
    brownianCompactOneLowerReference_apply,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

/-- Pulling back an event to the full paths bounds the tilted probability by
its free-bridge probability and the probability of a small normalizer. -/
theorem measure_compProd_brownianSoftNearestLowerCompactKernel_le {m : ℕ} {σ : ℝ}
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (ν : Measure (BrownianCompactOneLowerParameters m T)) [IsFiniteMeasure ν]
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) {S : Set (Fin (m+1) → C(Iic T,ℝ))} (mS : MeasurableSet S) :
    ((ν.compProd (brownianSoftNearestLowerCompactKernel m σ hT H)).map Prod.snd) S ≤
      ν {p | brownianSoftNearestLowerAcceptance m σ hT H p < δ} + δ⁻¹ *
        ((ν.compProd (brownianCompactOneLowerReference m σ hT)).map Prod.snd)
          ((brownianBridgeWindowRestrict T) ⁻¹' S) := by
  let W := topBlockSoftWeight m T H
  let R := brownianCompactOneLowerReference m σ hT
  have mW := measurable_topBlockSoftWeight m T H
  have hPos (p) : 0 < W p := brownianSoftBridgeTopBlockWeight_pos _ _ _
  have hLe (p) : W p ≤ 1 := brownianSoftBridgeTopBlockWeight_le_one _ _ hH _
  let _ : IsMarkovKernel (normalizedWeightedKernel R W) := isMarkovKernel_normalizedWeightedKernel R mW hPos hLe
  have hr := measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  rw [brownianSoftNearestLowerCompactKernel_eq_normalizedWeighted m σ hT H hH,Measure.compProd_map hr,
    Measure.map_map measurable_snd (measurable_id.prodMap hr),
    show Prod.snd ∘ Prod.map id (brownianBridgeWindowRestrict T) = (brownianBridgeWindowRestrict T) ∘ Prod.snd from rfl,
    ← Measure.map_map hr measurable_snd,Measure.map_apply hr mS]
  exact measure_map_snd_normalizedWeightedKernel_le ν R mW hPos hLe hδ (hr mS)

/-- Conditional acceptance control gives an endpoint-uniform small-ball
bound for the gap of any two resampled curves at an interior time. -/
theorem measure_compProd_brownianSoftNearestLowerCompactKernel_gap_smallBall_le {m : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {T s : ℝ≥0} (hs : 0 < s) (hsT : s < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (ν : Measure (BrownianCompactOneLowerParameters m T)) [IsProbabilityMeasure ν]
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) {i j : Fin (m+1)} (hij : i ≠ j) (ε : ℝ) :
    ((ν.compProd (brownianSoftNearestLowerCompactKernel m σ (hs.trans hsT) H)).map Prod.snd)
      {f | |f i ⟨s,hsT.le⟩-f j ⟨s,hsT.le⟩| ≤ ε} ≤
      ν {p | brownianSoftNearestLowerAcceptance m σ (hs.trans hsT) H p < δ} + δ⁻¹ *
      ENNReal.ofReal (((√(2*π*((2*(⟨σ^2,sq_nonneg σ⟩*brownianBridgeInteriorVariance T s):ℝ≥0):ℝ)))⁻¹)*(2*ε)) := by
  let q : Iic T := ⟨s,hsT.le⟩
  let S := {f : Fin (m+1) → C(Iic T,ℝ) | |f i q-f j q| ≤ ε}
  let R := brownianCompactOneLowerReference m σ (hs.trans hsT)
  let P := ENNReal.ofReal (((√(2*π*((2*(⟨σ^2,sq_nonneg σ⟩*brownianBridgeInteriorVariance T s):ℝ≥0):ℝ)))⁻¹)*(2*ε))
  have mSel (k : Fin (m+1)) : Measurable (fun f : Fin (m+1) → C(Iic T,ℝ) ↦ f k q) :=
    (ContinuousMap.measurable_eval q).comp (measurable_pi_apply k)
  have mS : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp ((mSel i).sub (mSel j))) measurable_const
  refine (measure_compProd_brownianSoftNearestLowerCompactKernel_le (hs.trans hsT) H hH ν hδ mS).trans ?_
  refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
  have hr := measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  let J := (brownianBridgeWindowRestrict T) ⁻¹' S
  have mJ : MeasurableSet J := hr mS
  change ((ν.compProd R).map Prod.snd) J ≤ P
  rw [Measure.map_apply measurable_snd mJ,
    show Prod.snd ⁻¹' J = (univ : Set (BrownianCompactOneLowerParameters m T)) ×ˢ J by ext r; simp,
    Measure.compProd_apply_prod MeasurableSet.univ mJ,Measure.restrict_univ]
  have hR (p : BrownianCompactOneLowerParameters m T) : R p J ≤ P := by
    unfold R
    rw [brownianCompactOneLowerReference_apply]
    exact brownianBridgeFamilyReferenceKernel_gap_smallBall hσ hs hsT
      (brownianCompactOneLowerBandParameters m T p) hij ε
  exact (lintegral_mono hR).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

/-- A uniform penalty bound on a compact path event transfers to the
resampling law when the conditional normalizer has a lower-tail bound. -/
theorem measure_compProd_brownianSoftNearestLowerCompactKernel_le_of_weight_le {m : ℕ} {σ : ℝ}
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (ν : Measure (BrownianCompactOneLowerParameters m T)) [IsProbabilityMeasure ν]
    {δ B : ℝ≥0∞} {S : Set (Fin (m+1) → C(Iic T,ℝ))} (mS : MeasurableSet S)
    (hWS : ∀ p f, brownianBridgeWindowRestrict T f ∈ S →
      brownianSoftBridgeTopBlockWeight T H ((brownianCompactOneLowerBandParameters m T p).2.2.1,f) ≤ B) :
    ((ν.compProd (brownianSoftNearestLowerCompactKernel m σ hT H)).map Prod.snd) S ≤
      ν {p | brownianSoftNearestLowerAcceptance m σ hT H p < δ} + δ⁻¹*B := by
  let K := brownianSoftNearestLowerCompactKernel m σ hT H
  let R := brownianCompactOneLowerReference m σ hT
  let Z := brownianSoftNearestLowerAcceptance m σ hT H
  let D := {p | Z p < δ}
  let _ := isMarkovKernel_brownianSoftNearestLowerCompactKernel m σ hT H hH
  have mD : MeasurableSet D := measurableSet_lt (measurable_brownianSoftNearestLowerAcceptance m σ hT H) measurable_const
  have mR := measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  let J := (brownianBridgeWindowRestrict T) ⁻¹' S
  have mJ : MeasurableSet J := mR mS
  have hK (p : BrownianCompactOneLowerParameters m T) : K p S ≤ D.indicator (fun _ ↦ 1) p + δ⁻¹*B := by
    by_cases hp : p ∈ D
    · rw [indicator_of_mem hp]
      exact (measure_mono (μ := K p) (subset_univ S)).trans ((measure_univ).le.trans (self_le_add_right _ _))
    · have hGood : δ ≤ Z p := le_of_not_gt hp
      rw [indicator_of_notMem hp,zero_add]
      unfold K
      rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map m σ hT H hH,
        brownianSoftBridgeBandTopProbability_toMeasure m σ hT H hH,
        Measure.map_apply mR mS,smul_apply,smul_eq_mul,withDensity_apply _ mJ]
      rw [← brownianCompactOneLowerReference_apply,← brownianSoftNearestLowerAcceptance_eq]
      apply mul_le_mul' (ENNReal.inv_le_inv.mpr hGood)
      refine (lintegral_mono_ae (g := fun _ ↦ B) ?_).trans ?_
      · filter_upwards [ae_restrict_mem mJ (μ := R p)] with f hf
        exact hWS p f hf
      · rw [lintegral_const,Measure.restrict_apply_univ]
        exact mul_le_of_le_one_right' (prob_le_one (μ := R p))
  change ((ν.compProd K).map Prod.snd) S ≤ _
  rw [Measure.map_apply measurable_snd mS,
    show Prod.snd ⁻¹' S = (univ : Set (BrownianCompactOneLowerParameters m T)) ×ˢ S by ext r; simp,
    Measure.compProd_apply_prod MeasurableSet.univ mS,Measure.restrict_univ]
  refine (lintegral_mono hK).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator mD),lintegral_indicator_const mD,lintegral_const,
    measure_univ,mul_one,one_mul]

end HalfSpaceKPZ
