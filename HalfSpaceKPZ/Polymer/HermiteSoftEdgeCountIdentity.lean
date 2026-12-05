module

public import HalfSpaceKPZ.Polymer.HermiteWeightedWindowCutoff
public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeGapIdentity
public import HalfSpaceKPZ.Polymer.AiryCountFredholm
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity

/-! # Exact finite multitime Hermite count generating identity -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Convert a physical Hermite point back to its soft-edge coordinate. -/
@[expose] def hermiteSoftEdgeCoordinate (N : ℕ) (x : ℝ) : ℝ :=
  (hermiteSoftEdgeSpatialMesh N)⁻¹*(x-2*√(N:ℝ))

/-- Translate a bounded deletion weight on upper edge rays into a
retention probability on the unscaled finite Hermite process. -/
@[expose] def hermiteSoftEdgeRetention {k : ℕ} (N : ℕ) (b : Fin (k+1) → ℝ)
    (d : Fin (k+1) × ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if h : j < k+1 then
    if b ⟨j,h⟩ < hermiteSoftEdgeCoordinate N x then 1-d (⟨j,h⟩,hermiteSoftEdgeCoordinate N x)
    else 1
  else 1

private theorem measurable_hermiteSoftEdgeRetention {k : ℕ} (N : ℕ) (b : Fin (k+1) → ℝ)
    (d : Fin (k+1) × ℝ → ℝ) (md : Measurable d) (j : ℕ) :
    Measurable (hermiteSoftEdgeRetention N b d j) := by
  have hX : Measurable (hermiteSoftEdgeCoordinate N) := (measurable_id.sub_const _).const_mul _
  change Measurable (fun x ↦ hermiteSoftEdgeRetention N b d j x)
  by_cases hj : j < k+1
  · simp only [hermiteSoftEdgeRetention,dite_eq_left hj]
    exact Measurable.ite (measurableSet_lt measurable_const hX)
      (measurable_const.sub (md.comp (measurable_const.prodMk hX))) measurable_const
  · simp only [hermiteSoftEdgeRetention,dite_eq_right hj]
    exact measurable_const

private theorem hermiteSoftEdgeRetention_on_label {k : ℕ} (N : ℕ) (b : Fin (k+1) → ℝ)
    (d : Fin (k+1) × ℝ → ℝ) (j : Fin (k+1)) (x : ℝ) :
    hermiteSoftEdgeRetention N b d j.val x =
      if b j < hermiteSoftEdgeCoordinate N x then 1-d (j,hermiteSoftEdgeCoordinate N x) else 1 := by
  simp only [hermiteSoftEdgeRetention,dite_eq_left j.isLt,Fin.eta]

private theorem hermiteSoftEdgeRetention_bounds {k : ℕ} (N : ℕ) (b : Fin (k+1) → ℝ)
    (d : Fin (k+1) × ℝ → ℝ) (hd₀ : ∀ p, 0 ≤ d p) (hd₁ : ∀ p, d p ≤ 1) (j : ℕ) (x : ℝ) :
    0 ≤ hermiteSoftEdgeRetention N b d j x ∧ hermiteSoftEdgeRetention N b d j x ≤ 1 := by
  by_cases hj : j < k+1
  · rw [hermiteSoftEdgeRetention,dite_eq_left hj]
    split
    · exact ⟨sub_nonneg.mpr (hd₁ _),sub_le_self _ (hd₀ _)⟩
    · exact ⟨zero_le_one,le_rfl⟩
  · rw [hermiteSoftEdgeRetention,dite_eq_right hj]
    exact ⟨zero_le_one,le_rfl⟩

private theorem weighted_hermite_observation_affine {k : ℕ} (N : ℕ) (b : Fin (k+1) → ℝ)
    (d : Fin (k+1) × ℝ → ℝ) (md : Measurable d) (hN : 0 < N) :
    let s := 2*√(N:ℝ)
    let δ := hermiteSoftEdgeSpatialMesh N
    let φ (p : Fin (k+1) × ℝ) := (p.1,s+δ*p.2)
    MeasurePreserving φ
      (ENNReal.ofReal δ • (extendedAiryGapRegion b).withDensity (fun p ↦ ENNReal.ofReal (d p)))
      ((hermiteObservationMeasure k).withDensity
        (fun p ↦ ENNReal.ofReal (1-hermiteSoftEdgeRetention N b d p.1.val p.2))) := by
  intro s δ φ
  have hδ : 0 < δ := by unfold δ hermiteSoftEdgeSpatialMesh; positivity
  let T : Set (Fin (k+1) × ℝ) := {p | s+δ*b p.1 < p.2}
  let f (p : Fin (k+1) × ℝ) := ENNReal.ofReal (d (p.1,hermiteSoftEdgeCoordinate N p.2))
  have mT : MeasurableSet T :=
    measurableSet_lt ((measurable_of_countable (fun j ↦ s+δ*b j)).comp measurable_fst) measurable_snd
  have hX : Measurable (hermiteSoftEdgeCoordinate N) := (measurable_id.sub_const _).const_mul _
  have mf : Measurable f :=
    (md.comp (measurable_fst.prodMk (hX.comp measurable_snd))).ennreal_ofReal
  have hE (x : ℝ) : hermiteSoftEdgeCoordinate N x = δ⁻¹*(x-s) := rfl
  have hInv (u : ℝ) : hermiteSoftEdgeCoordinate N (s+δ*u) = u := by
    rw [hE,add_sub_cancel_left,← mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
  have hThreshold (p : Fin (k+1) × ℝ) : b p.1 < hermiteSoftEdgeCoordinate N p.2 ↔ p ∈ T := by
    change b p.1 < _ ↔ s+δ*b p.1 < p.2
    rw [hE,lt_inv_mul_iff₀ hδ]
    constructor <;> intro h <;> linarith only [h]
  have hW : (fun p : Fin (k+1) × ℝ ↦ ENNReal.ofReal (1-hermiteSoftEdgeRetention N b d p.1.val p.2)) =
      T.indicator f := by
    funext p
    rw [hermiteSoftEdgeRetention_on_label]
    by_cases hp : p ∈ T
    · have he := (hThreshold p).mpr hp
      simp only [he,ite_true,sub_sub_cancel,indicator_of_mem hp,f]
    · have he := (hThreshold p).not.mpr hp
      simp only [he,ite_false,sub_self,ENNReal.ofReal_zero,indicator_of_notMem hp]
  have hF : f ∘ φ = fun p ↦ ENNReal.ofReal (d p) := by
    funext p
    simp only [Function.comp_apply,f,φ,hInv,Prod.eta]
  have hPres := measurePreserving_hermiteGap_affine b s δ hδ
  refine ⟨hPres.measurable,?_⟩
  rw [hW,withDensity_indicator mT,← withDensity_smul_measure,← hF]
  exact map_withDensity_of_comp hPres f mf

private theorem gramFredholmDet_hermiteWeighted_softEdge {k : ℕ} (n : ℕ)
    (t b : Fin (k+1) → ℝ) (ht : StrictMono t)
    (d : Fin (k+1) × ℝ → ℝ) (md : Measurable d) :
    gramFredholmDet ((hermiteObservationMeasure k).withDensity
      (fun p ↦ ENNReal.ofReal (1-hermiteSoftEdgeRetention (n+1) b d p.1.val p.2)))
      (hermiteUnboundedWindowKernel (n+1) k (hermiteSoftEdgeCorrelations n t ht)) =
    gramFredholmDet ((extendedAiryGapRegion b).withDensity (fun p ↦ ENNReal.ofReal (d p)))
      (hermiteSoftEdgeKernel n t) := by
  let N := n+1
  let r := hermiteSoftEdgeCorrelations n t ht
  let τ (j : Fin (k+1)) := hermiteSoftEdgeTimeMesh N*t j
  let s := 2*√(N:ℝ)
  let δ := hermiteSoftEdgeSpatialMesh N
  let φ (p : Fin (k+1) × ℝ) := (p.1,s+δ*p.2)
  let U := unshiftedExtendedHermiteKernel N τ
  have hδ : 0 < δ := by unfold δ hermiteSoftEdgeSpatialMesh N; positivity
  have hτ : StrictMono τ := by
    intro i j h
    exact mul_lt_mul_of_pos_left (ht h) (by unfold hermiteSoftEdgeTimeMesh N; positivity)
  have hStep (p q : Fin (k+1)) (h : q.val = p.val+1) : -Real.log (r p.val) = τ q-τ p := by
    have hq : p.val+1 < k+1 := h ▸ q.isLt
    have he : (⟨p.val+1,hq⟩ : Fin (k+1)) = q := (Fin.ext h).symm
    simp only [r,hermiteSoftEdgeCorrelations,dite_eq_left hq,Real.log_exp,neg_neg,he]
    change hermiteSoftEdgeTimeMesh N * (t q-t p) = _
    simp only [τ,mul_sub]
  have hU := hermiteUnboundedWindowKernel_eq_unshifted τ hτ r hStep N
  have hPres := weighted_hermite_observation_affine N b d md (by unfold N; omega)
  have mU : Measurable (Function.uncurry U) := by
    change Measurable (Function.uncurry (unshiftedExtendedHermiteKernel N τ))
    rw [← hU]
    unfold hermiteUnboundedWindowKernel
    exact measurable_compactExtendedKernel _
      ((continuous_labelledStepKernel (k := k) (ouMehlerPropagator r)
        (fun j ↦ continuous_symmetricMehlerKernel _)).measurable) k _ _
      (fun i ↦ (continuous_labelledMode 0 _ (continuous_gaussianHermiteFunction i.val)).measurable)
      (fun i ↦ (continuous_labelledMode k _ (continuous_gaussianHermiteFunction i.val)).measurable)
  let _ : SigmaFinite (extendedAiryGapRegion b) := by unfold extendedAiryGapRegion; infer_instance
  have hMap := gramFredholmDet_eq_of_measurePreserving hPres U mU
  rw [gramFredholmDet_smul_measure _ hδ] at hMap
  let w (p : Fin (k+1) × ℝ) := exp (-(N:ℝ)*τ p.1)
  have hGauge : hermiteSoftEdgeKernel n t =
      (fun p q ↦ w p * (δ*U (φ p) (φ q)) * (w q)⁻¹) := by
    funext p q
    change δ*shiftedExtendedHermiteKernel N (τ (φ p).1) (φ p).2 (τ (φ q).1) (φ q).2 = _
    rw [shiftedExtendedHermiteKernel_gauge N τ hτ (φ p) (φ q)]
    change δ*(w p*U (φ p) (φ q)*(w q)⁻¹) = _
    ring
  rw [hU,hGauge,gramFredholmDet_conjugate _ _ w (fun p ↦ (exp_pos _).ne')]
  exact hMap.symm

/-- The exact full finite Hermite weighted generating functional. This
is the multitime count identity at each fixed rank, before any edge limit. -/
theorem hermiteSoftEdgeCountWeight_eq_fredholm {k : ℕ} (n : ℕ) (t b : Fin (k+1) → ℝ)
    (ht : StrictMono t) (d : Fin (k+1) × ℝ → ℝ) (md : Measurable d)
    (hd₀ : ∀ p, 0 ≤ d p) (hd₁ : ∀ p, d p ≤ 1) :
    (∫ ω, hermiteSoftEdgeCountWeight n b d ω
      ∂noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)) =
    gramFredholmDet ((extendedAiryGapRegion b).withDensity (fun p ↦ ENNReal.ofReal (d p)))
      (hermiteSoftEdgeKernel n t) := by
  let w := hermiteSoftEdgeRetention (n+1) b d
  have mw (j : ℕ) : Measurable (w j) := measurable_hermiteSoftEdgeRetention _ b d md j
  have hw₀ (j) (x) := (hermiteSoftEdgeRetention_bounds (n+1) b d hd₀ hd₁ j x).1
  have hw₁ (j) (x) := (hermiteSoftEdgeRetention_bounds (n+1) b d hd₀ hd₁ j x).2
  let r := hermiteSoftEdgeCorrelations n t ht
  have mD : Measurable (fun p : Fin (k+1) × ℝ ↦ 1-w p.1.val p.2) := by
    apply measurable_from_prod_countable_right
    intro j
    exact measurable_const.sub (mw j.val)
  have hFd := tendsto_hermiteSymmetricWindowCountFredholm_unbounded (n+1) k r
    (fun p ↦ 1-w p.1.val p.2) mD (fun p ↦ sub_le_self _ (hw₀ p.1.val p.2))
  have hPath := tendsto_hermiteSymmetricWindowCountFredholm_pathWeight (n+1) k r w mw hw₀ hw₁
  have hExact := tendsto_nhds_unique hPath hFd
  rw [gramFredholmDet_hermiteWeighted_softEdge n t b ht d md] at hExact
  convert hExact using 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  unfold hermiteSoftEdgeCountWeight
  rw [Fintype.prod_prod_type]
  simp only [w,hermiteSoftEdgeRetention_on_label,hermiteSoftEdgeCoordinate,hermiteSoftEdgeConfiguration]
  rfl

/-- The exact finite-dimensional weighted identity holds at every
particle number and every strictly increasing vector of observation times. -/
theorem hermiteMultitimeCountGeneratingIdentity_proved {k : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t) :
    HermiteMultitimeCountGeneratingIdentity t ht := by
  intro b d md hd₀ hd₁
  exact Filter.Eventually.of_forall fun n ↦ hermiteSoftEdgeCountWeight_eq_fredholm n t b ht d md hd₀ hd₁

end HalfSpaceKPZ.Polymer
