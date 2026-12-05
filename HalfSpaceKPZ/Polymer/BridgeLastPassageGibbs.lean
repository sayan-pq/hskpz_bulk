module

public import HalfSpaceKPZ.Polymer.BridgeLastPassageUniqueness
public import HalfSpaceKPZ.Polymer.AiryTopBlockGibbsProjections
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Transfer of finite geodesic uniqueness through Brownian Gibbs resampling -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- A deterministic line ensemble has a unique vector of maximizing jump times. -/
@[expose] def HasUniqueLastPassageGeodesic (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (s t : ℝ) : Prop :=
  ∃! u : Fin (k+2) → ℝ, u ∈ lineEnsembleJumpTimes k s t ∧
    lineEnsembleLastPassage f base k s t = lineEnsemblePathWeight f base k u

/-- Maximizing clock uniqueness is a measurable event on continuous paths. -/
theorem measurableSet_hasUniqueLastPassageGeodesic (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    MeasurableSet {f | HasUniqueLastPassageGeodesic f base k s t} := by
  let S := lineEnsembleJumpTimes k s t
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_lineEnsembleJumpTimes k s t)
  let P := ℕ → C(ℝ,ℝ)
  let F (p : P × S) := lineEnsemblePathWeight p.1 base k p.2
  have hF : Continuous F := (continuous_lineEnsemblePathWeight base k).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  let A (i : Fin (k+2)) : Set P :=
    (fun f : P ↦ (f,(0:ℝ))) ⁻¹' Set.ofPred (LinearTiltMaximizersAgree F (fun u : S ↦ u.val i))
  have hA (i : Fin (k+2)) : MeasurableSet (A i) :=
    (measurableSet_linearTiltMaximizersAgree hF ((continuous_apply i).comp continuous_subtypeVal)).preimage
      (measurable_id.prodMk measurable_const)
  have hEq : {f | HasUniqueLastPassageGeodesic f base k s t} = ⋂ i : Fin (k+2), A i := by
    ext f
    simp only [Set.mem_ofPred_eq,mem_iInter,A,mem_preimage,LinearTiltMaximizersAgree,F,zero_mul,add_zero]
    obtain ⟨w,hw,he,hW⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst
    constructor
    · rintro ⟨u,hu,hU⟩ i v q hv hq
      have hV : v.val = u := hU v ⟨v.property,le_antisymm
        (he.trans_le (hv ⟨w,hw⟩)) (lineEnsemblePathWeight_le_lastPassage f base k v.property)⟩
      have hQ : q.val = u := hU q ⟨q.property,le_antisymm
        (he.trans_le (hq ⟨w,hw⟩)) (lineEnsemblePathWeight_le_lastPassage f base k q.property)⟩
      rw [hV,hQ]
    · intro h
      refine ⟨w,⟨hw,he⟩,fun v hv ↦ ?_⟩
      funext i
      exact h i ⟨v,hv.1⟩ ⟨w,hw⟩
        (fun q ↦ (hW q q.property).trans_eq (he.symm.trans hv.2)) (fun q ↦ hW q q.property)
  rw [hEq]
  exact MeasurableSet.iInter hA

private theorem jumpTimes_translate {k : ℕ} {s t a : ℝ} {u : Fin (k+2) → ℝ}
    (hu : u ∈ lineEnsembleJumpTimes k s t) :
    (fun i ↦ a+u i) ∈ lineEnsembleJumpTimes k (a+s) (a+t) :=
  ⟨fun _ _ hij ↦ add_le_add (le_refl a) (hu.1 hij),
    by change a+u 0 = a+s; rw [hu.2.1],
    by change a+u (Fin.last (k+1)) = a+t; rw [hu.2.2]⟩

private theorem jumpTimes_translate_inv {k : ℕ} {s t a : ℝ} {u : Fin (k+2) → ℝ}
    (hu : u ∈ lineEnsembleJumpTimes k (a+s) (a+t)) :
    (fun i ↦ u i-a) ∈ lineEnsembleJumpTimes k s t :=
  ⟨fun _ _ hij ↦ sub_le_sub_right (hu.1 hij) _,
    by change u 0-a = s; rw [hu.2.1]; ring,
    by change u (Fin.last (k+1))-a = t; rw [hu.2.2]; ring⟩

/-- Local equality after translating time on the active lines carries
uniqueness of the finite geodesic to the translated endpoints. -/
theorem hasUniqueLastPassageGeodesic_translate {f g : ℕ → C(ℝ,ℝ)} (base k : ℕ)
    {a s t : ℝ} (hst : s ≤ t)
    (h : ∀ i ≤ k, ∀ x ∈ Icc s t, g (base+i) x = f (base+i) (a+x)) :
    HasUniqueLastPassageGeodesic g base k s t ↔
      HasUniqueLastPassageGeodesic f base k (a+s) (a+t) := by
  let A (u : Fin (k+2) → ℝ) (i : Fin (k+2)) := a+u i
  let B (u : Fin (k+2) → ℝ) (i : Fin (k+2)) := u i-a
  have hAB (u : Fin (k+2) → ℝ) : A (B u) = u := by funext i; unfold A B; ring
  have hBA (u : Fin (k+2) → ℝ) : B (A u) = u := by funext i; unfold A B; ring
  have hW (u : Fin (k+2) → ℝ) (hu : u ∈ lineEnsembleJumpTimes k s t) :
      lineEnsemblePathWeight g base k u = lineEnsemblePathWeight f base k (A u) := by
    have hT (i : Fin (k+2)) : u i ∈ Icc s t :=
      ⟨hu.2.1 ▸ hu.1 (Fin.zero_le _),hu.2.2 ▸ hu.1 (Fin.le_last _)⟩
    unfold lineEnsemblePathWeight
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h _ (Nat.sub_le _ _) _ (hT i.succ),h _ (Nat.sub_le _ _) _ (hT i.castSucc)]
  have hWT (v : Fin (k+2) → ℝ) (hv : v ∈ lineEnsembleJumpTimes k (a+s) (a+t)) :
      lineEnsemblePathWeight f base k v = lineEnsemblePathWeight g base k (B v) := by
    rw [hW (B v) (jumpTimes_translate_inv hv),hAB]
  have hL : lineEnsembleLastPassage g base k s t = lineEnsembleLastPassage f base k (a+s) (a+t) := by
    obtain ⟨u,hu,hU,_⟩ := exists_lineEnsembleLastPassage_maximizer g base k hst
    obtain ⟨v,hv,hV,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k (add_le_add (le_refl a) hst)
    exact le_antisymm (hU.trans_le ((hW u hu).trans_le (lineEnsemblePathWeight_le_lastPassage f base k
      (jumpTimes_translate hu)))) (hV.trans_le ((hWT v hv).trans_le (lineEnsemblePathWeight_le_lastPassage g base k
      (jumpTimes_translate_inv hv))))
  constructor
  · rintro ⟨u,hu,hU⟩
    refine ⟨A u,⟨jumpTimes_translate hu.1,hL.symm.trans (hu.2.trans (hW u hu.1))⟩,fun v hv ↦ ?_⟩
    have hEq := hU (B v) ⟨jumpTimes_translate_inv hv.1,hL.trans (hv.2.trans (hWT v hv.1))⟩
    rw [← hEq,hAB]
  · rintro ⟨v,hv,hV⟩
    refine ⟨B v,⟨jumpTimes_translate_inv hv.1,hL.trans (hv.2.trans (hWT v hv.1))⟩,fun u hu ↦ ?_⟩
    have hEq := hV (A u) ⟨jumpTimes_translate hu.1,hL.symm.trans (hu.2.trans (hW u hu.1))⟩
    rw [← hEq,hBA]

/-- Conditioning independent bridges on the hard Gibbs avoidance event
preserves almost-sure uniqueness of the finite path. -/
theorem ae_avoidingBridgeBlockLastPassage_unique_maximizer {k l u : ℕ}
    {σ : ℝ} (hσ : σ ≠ 0) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters (k+1) l u) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < (T:ℝ)) :
    ∀ᵐ q ∂brownianAvoidingBridgeFamilyKernel σ hT p,
      HasUniqueLastPassageGeodesic (bridgeBlockLastPassageLines q) 0 k s t := by
  have h := ae_bridgeBlockLastPassage_unique_maximizer hσ p.1 p.2.1 hs hst ht
  rw [← brownianBridgeFamilyReferenceKernel_apply_pi σ hT p] at h
  let μ := brownianBridgeFamilyReferenceKernel σ hT p
  let A : Set (BrownianBridgeFamily (k+1)) := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
  change ∀ᵐ q ∂(if μ A = 0 then μ else (μ A)⁻¹ • μ.restrict A), _
  by_cases hA : μ A = 0
  · rw [ite_eq_left hA]
    exact h
  · rw [ite_eq_right hA]
    exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

/-- Extend a restricted bridge window continuously after its right endpoint. -/
private def extendAiryBridgeWindow {k : ℕ} {T : ℝ≥0} (p : AiryTopBlockWindow k T) :
    Fin (k+1) → C(ℝ≥0,ℝ) :=
  fun i ↦ (p i).comp ⟨fun t ↦ ⟨min t T,min_le_right _ _⟩,
    (continuous_id.min continuous_const).subtype_mk (fun _ ↦ min_le_right _ _)⟩

private theorem continuous_extendAiryBridgeWindow {k : ℕ} {T : ℝ≥0} :
    Continuous (extendAiryBridgeWindow (k := k) (T := T)) := by
  exact continuous_pi fun _ ↦ (ContinuousMap.continuous_precomp _).comp (continuous_apply _)

private theorem extendAiryBridgeWindow_restrict_apply {k : ℕ} {T : ℝ≥0}
    (q : Fin (k+1) → C(ℝ≥0,ℝ)) (i : Fin (k+1)) {t : ℝ≥0} (ht : t ≤ T) :
    extendAiryBridgeWindow (fun j ↦ (q j).restrict (Iic T)) i t = q i t := by
  simp only [extendAiryBridgeWindow,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    ContinuousMap.restrict_apply,min_eq_left ht]

/-- The exact top-block Brownian Gibbs identity implies almost-sure
uniqueness of the finite parabolic Airy geodesic at fixed endpoints. -/
theorem ae_parabolicAiryLastPassage_unique_maximizer_of_topBlockGibbs
    (hGibbs : ParabolicAiryTopBlockBrownianGibbs) (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, HasUniqueLastPassageGeodesic f 0 k s t := by
  let b := t-s
  let T : ℝ≥0 := ⟨b+1,by dsimp [b]; linarith⟩
  have hb : 0 ≤ b := sub_nonneg.mpr hst
  have hT : 0 < T := by change 0 < b+1; linarith
  have hbT : b < (T:ℝ) := by change b < b+1; linarith
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  let : LocallyCompactSpace (Iic s ∪ Ici (s+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let W (p : AiryTopBlockWindow k T) := HasUniqueLastPassageGeodesic
    (bridgeBlockLastPassageLines (extendAiryBridgeWindow p)) 0 k 0 b
  have mW : MeasurableSet (Set.ofPred W) := (measurableSet_hasUniqueLastPassageGeodesic 0 k hb).preimage
    (((continuous_bridgeBlockLastPassageLines k).comp continuous_extendAiryBridgeWindow).measurable)
  have mRest : Measurable (fun (q : BrownianBridgeFamily (k+1)) i ↦ (q i).restrict (Iic T)) := by
    apply Measurable.of_eval
    intro i
    exact ((ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp
      (measurable_pi_apply i))
  have hK (p : AiryTopBlockExterior k s T) : ∀ᵐ q ∂airyTopBlockBridgeKernel k s hT p, W q := by
    have h := ae_avoidingBridgeBlockLastPassage_unique_maximizer ((Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2)).ne') hT
      (airyTopBlockBridgeParameters k s T p) (show (0:ℝ) ≤ 0 from le_rfl) hb hbT
    unfold airyTopBlockBridgeKernel
    rw [Kernel.map_apply _ mRest,Kernel.comap_apply]
    apply (ae_map_iff mRest.aemeasurable mW).mpr
    filter_upwards [h] with q hq
    have hEq := hasUniqueLastPassageGeodesic_translate (f := bridgeBlockLastPassageLines q)
      (g := bridgeBlockLastPassageLines (extendAiryBridgeWindow (fun i ↦ (q i).restrict (Iic T))))
      0 k (a := 0) hb (by
        intro i hi x hx
        have hxn : x.toNNReal ≤ T := by exact_mod_cast (Real.coe_toNNReal _ hx.1).trans_le (hx.2.trans hbT.le)
        simp only [bridgeBlockLastPassageLines,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
          zero_add]
        exact extendAiryBridgeWindow_restrict_apply q _ hxn)
    exact hEq.mpr (by simpa only [zero_add] using hq)
  have hAE : ∀ᵐ p ∂((parabolicAiryRankedPathLaw.map (airyTopBlockExterior k s T)).compProd
      (airyTopBlockBridgeKernel k s hT)), W p.2 :=
    Measure.ae_compProd_of_ae_ae (measurable_snd mW) (ae_of_all _ hK)
  rw [← hGibbs k s T hT] at hAE
  have hMeas := (continuous_airyTopBlockExterior k s T).measurable.prodMk
    (continuous_airyTopBlockWindow k s T).measurable
  have hW : ∀ᵐ f ∂parabolicAiryRankedPathLaw, W (airyTopBlockWindow k s T f) :=
    ae_of_ae_map hMeas.aemeasurable hAE
  filter_upwards [hW] with f hf
  have hEq := hasUniqueLastPassageGeodesic_translate (f := f)
    (g := bridgeBlockLastPassageLines (extendAiryBridgeWindow (airyTopBlockWindow k s T f)))
    0 k (a := s) hb (by
      intro i hi x hx
      have hxn : x.toNNReal ≤ T := by exact_mod_cast (Real.coe_toNNReal _ hx.1).trans_le (hx.2.trans hbT.le)
      simp only [bridgeBlockLastPassageLines,extendAiryBridgeWindow,airyTopBlockWindow,
        ContinuousMap.comp_apply,ContinuousMap.coe_mk,Nat.zero_add,min_eq_left hi,min_eq_left hxn,
        Real.coe_toNNReal _ hx.1])
  have he : s+b = t := by unfold b; ring
  simpa only [add_zero,he] using hEq.mp hf

end HalfSpaceKPZ.Polymer
