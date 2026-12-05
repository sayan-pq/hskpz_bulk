module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassage
public import HalfSpaceKPZ.Probability.BrownianBridgePrefixTilt
public import HalfSpaceKPZ.Probability.LinearTiltMaximizers
import Mathlib.Data.Fin.Rev

/-! # Uniqueness of finite last passage in an independent bridge block -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- View a finite bridge block as a real-time line ensemble. Times below
zero and lines outside the block are clamped. -/
@[expose] def bridgeBlockLastPassageLines {k : ℕ} (p : Fin (k+1) → C(ℝ≥0,ℝ))
    (i : ℕ) : C(ℝ,ℝ) :=
  (p ⟨min i k,lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩).comp
    ⟨Real.toNNReal,continuous_real_toNNReal⟩

theorem continuous_bridgeBlockLastPassageLines (k : ℕ) :
    Continuous (bridgeBlockLastPassageLines (k := k)) := by
  apply continuous_pi
  intro i
  exact (ContinuousMap.continuous_precomp _).comp (continuous_apply _)

/-- The time that a descending path spends on line `i`. -/
@[expose] def bridgeLastPassageDuration {k : ℕ} (i : Fin (k+1)) (u : Fin (k+2) → ℝ) : ℝ :=
  u i.rev.succ-u i.rev.castSucc

private theorem continuous_bridgeLastPassageDuration {k : ℕ} (i : Fin (k+1)) :
    Continuous (bridgeLastPassageDuration i) := (continuous_apply _).sub (continuous_apply _)

private theorem bridgeLastPassageDuration_injective_on_jumpTimes {k : ℕ} {s t : ℝ}
    {u v : Fin (k+2) → ℝ} (hu : u ∈ lineEnsembleJumpTimes k s t) (hv : v ∈ lineEnsembleJumpTimes k s t)
    (h : ∀ i, bridgeLastPassageDuration i u = bridgeLastPassageDuration i v) : u = v := by
  funext j
  induction j using Fin.induction with
  | zero => exact hu.2.1.trans hv.2.1.symm
  | succ j ih =>
    have he := h j.rev
    simp only [bridgeLastPassageDuration,Fin.rev_rev] at he
    linarith only [he,ih]

private theorem bridgeTimes_mem_prefix {k : ℕ} {s t : ℝ} {m : ℝ≥0} (hs : 0 ≤ s) (ht : t ≤ (m:ℝ))
    {u : Fin (k+2) → ℝ} (hu : u ∈ lineEnsembleJumpTimes k s t) (j : Fin (k+2)) :
    0 ≤ u j ∧ (u j).toNNReal ≤ m := by
  have h₁ : 0 ≤ u j := hs.trans (hu.2.1 ▸ hu.1 (Fin.zero_le _))
  have h₂ : u j ≤ (m:ℝ) := (show u j ≤ t from hu.2.2 ▸ hu.1 (Fin.le_last _)).trans ht
  exact ⟨h₁,by exact_mod_cast (Real.coe_toNNReal _ h₁).trans_le h₂⟩

private theorem bridgePathWeight_insertNth_linear {k : ℕ} (i : Fin (k+1))
    (rest : Fin k → C(ℝ≥0,ℝ)) {p r : C(ℝ≥0,ℝ)} {a : ℝ} {m : ℝ≥0}
    (hP : ∀ z ≤ m, p z = r z+a*(z:ℝ)) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ (m:ℝ))
    {u : Fin (k+2) → ℝ} (hu : u ∈ lineEnsembleJumpTimes k s t) :
    lineEnsemblePathWeight (bridgeBlockLastPassageLines (i.insertNth p rest)) 0 k u =
      lineEnsemblePathWeight (bridgeBlockLastPassageLines (i.insertNth r rest)) 0 k u+
        a*bridgeLastPassageDuration i u := by
  let w (q : Fin (k+1) → C(ℝ≥0,ℝ)) (j : Fin (k+1)) :=
    (q j.rev) (u j.succ).toNNReal-(q j.rev) (u j.castSucc).toNNReal
  have he (q : Fin (k+1) → C(ℝ≥0,ℝ)) :
      lineEnsemblePathWeight (bridgeBlockLastPassageLines q) 0 k u = ∑ j : Fin (k+1), w q j := by
    unfold lineEnsemblePathWeight
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hRev : (⟨min (0+(k-j.val)) k,by omega⟩ : Fin (k+1)) = j.rev := by
      apply Fin.ext
      simp only [Nat.zero_add,min_eq_left (Nat.sub_le k j.val),Fin.val_rev]
      omega
    simp only [w,bridgeBlockLastPassageLines,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hRev]
  simp only [he]
  have hTerm (j : Fin (k+1)) : w (i.insertNth p rest) j = w (i.insertNth r rest) j+
      (if j = i.rev then a*bridgeLastPassageDuration i u else 0) := by
    by_cases hj : j = i.rev
    · subst j
      have h₁ := bridgeTimes_mem_prefix hs ht hu i.rev.succ
      have h₂ := bridgeTimes_mem_prefix hs ht hu i.rev.castSucc
      simp only [w,Fin.rev_rev,Fin.insertNth_apply_same,ite_true,
        hP _ h₁.2,hP _ h₂.2,Real.coe_toNNReal _ h₁.1,Real.coe_toNNReal _ h₂.1,bridgeLastPassageDuration]
      ring
    · have hJ : j.rev ≠ i := fun h ↦ hj (by simpa only [Fin.rev_rev] using congrArg Fin.rev h)
      obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hJ
      simp only [w,← hl,Fin.insertNth_apply_succAbove,ite_eq_right hj,add_zero]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq' _ _ (fun _ ↦ a*bridgeLastPassageDuration i u)]
  simp

private def BridgeLastPassageClockAgree {k : ℕ} (s t : ℝ) (i : Fin (k+1))
    (p : Fin (k+1) → C(ℝ≥0,ℝ)) : Prop :=
  let W := lineEnsemblePathWeight (bridgeBlockLastPassageLines p) 0 k
  ∀ u v : lineEnsembleJumpTimes k s t, (∀ w : lineEnsembleJumpTimes k s t, W w ≤ W u) →
    (∀ w : lineEnsembleJumpTimes k s t, W w ≤ W v) →
      bridgeLastPassageDuration i u = bridgeLastPassageDuration i v

private theorem measurableSet_bridgeLastPassageClockAgree {k : ℕ} (s t : ℝ) (i : Fin (k+1)) :
    MeasurableSet (Set.ofPred (BridgeLastPassageClockAgree s t i)) := by
  let S := lineEnsembleJumpTimes k s t
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_lineEnsembleJumpTimes k s t)
  let F (p : (Fin (k+1) → C(ℝ≥0,ℝ)) × S) :=
    lineEnsemblePathWeight (bridgeBlockLastPassageLines p.1) 0 k p.2
  have hF : Continuous F := (continuous_lineEnsemblePathWeight 0 k).comp
    (((continuous_bridgeBlockLastPassageLines k).comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  have hG : Continuous (fun u : S ↦ bridgeLastPassageDuration i u.val) :=
    (continuous_bridgeLastPassageDuration i).comp continuous_subtypeVal
  have h := measurableSet_linearTiltMaximizersAgree hF hG
  have hPre := h.preimage (measurable_id.prodMk (measurable_const (a := (0:ℝ))))
  change MeasurableSet {p | BridgeLastPassageClockAgree s t i p}
  simpa only [preimage,Set.mem_ofPred_eq,LinearTiltMaximizersAgree,zero_mul,add_zero,id_eq,F,S,
    BridgeLastPassageClockAgree] using hPre

private theorem ae_bridgeLastPassageClockAgree_one {k : ℕ} (s t : ℝ) (i : Fin (k+1))
    (hs : 0 ≤ s) {T : ℝ≥0} (ht : t < (T:ℝ)) (hst : s ≤ t)
    {σ : ℝ} (hσ : σ ≠ 0) (x y : ℝ) (rest : Fin k → C(ℝ≥0,ℝ)) :
    ∀ᵐ p ∂scaledBrownianBridgeReferenceMeasure σ T x y,
      BridgeLastPassageClockAgree s t i (i.insertNth p rest) := by
  let P := C(ℝ≥0,ℝ)
  let S := lineEnsembleJumpTimes k s t
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_lineEnsembleJumpTimes k s t)
  let m : ℝ≥0 := (t.toNNReal+T)/2
  have htT : t.toNNReal < T := by exact_mod_cast (Real.coe_toNNReal t (hs.trans hst)).trans_lt ht
  have hmT : m < T := (div_lt_iff₀ two_pos).mpr (by
    simpa only [mul_two] using add_lt_add_left htT T)
  have htm : t.toNNReal ≤ m := (le_div_iff₀ two_pos).mpr (by
    simpa only [mul_two] using add_le_add_right htT.le t.toNNReal)
  have hm : 0 < m := by unfold m; exact div_pos (add_pos_of_nonneg_of_pos zero_le (zero_le.trans_lt htT)) two_pos
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htm' : t ≤ (m:ℝ) := (Real.coe_toNNReal t (hs.trans hst)).symm.le.trans htm
  let F (p : P × S) := lineEnsemblePathWeight (bridgeBlockLastPassageLines (i.insertNth p.1 rest)) 0 k p.2
  let G (q : S) := (σ/(m:ℝ))*bridgeLastPassageDuration i q
  have hIns : Continuous (fun p : P ↦ i.insertNth (α := fun _ ↦ P) p rest) := by
    apply continuous_pi
    exact i.forall_iff_succAbove.mpr ⟨by simp_rw [Fin.insertNth_apply_same]; exact continuous_id,
      fun j ↦ by simpa only [Fin.insertNth_apply_succAbove] using continuous_const⟩
  have hF : Continuous F := (continuous_lineEnsemblePathWeight 0 k).comp
    (((continuous_bridgeBlockLastPassageLines k).comp (hIns.comp continuous_fst)).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  have hG : Continuous G := continuous_const.mul ((continuous_bridgeLastPassageDuration i).comp continuous_subtypeVal)
  let R := brownianBridgePrefixResidual σ m T x y
  let E := brownianBridgePrefixTilt m T
  let μ := brownianPathLaw.map R
  let ν := brownianPathLaw.map E
  have mR : Measurable R := measurable_brownianBridgePrefixResidual σ m T x y
  have mE : Measurable E := measurable_brownianBridgePrefixTilt m T
  have hFact : brownianPathLaw.map (fun p ↦ (R p,E p)) = μ.prod ν :=
    (indepFun_brownianBridgePrefixResidual_tilt σ hm hmT x y).map_prod_eq_prod_map_map
      mR.aemeasurable mE.aemeasurable
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).mpr inferInstance
  let : NullSingletonClass ν := nullSingletonClass_brownianBridgePrefixTilt hm hmT
  have h := ae_prod_linearTiltMaximizersAgree hF hG μ ν
  rw [← hFact] at h
  have hAE := ae_of_ae_map (mR.prodMk mE).aemeasurable h
  unfold scaledBrownianBridgeReferenceMeasure
  have mB : Measurable (scaledBrownianBridgePath σ T x y) :=
    (measurable_brownianBridgePath T (x/σ) (y/σ)).const_smul σ
  apply (ae_map_iff mB.aemeasurable
    ((measurableSet_bridgeLastPassageClockAgree s t i).preimage hIns.measurable)).mpr
  filter_upwards [hAE] with p hp
  let W := lineEnsemblePathWeight (bridgeBlockLastPassageLines (i.insertNth (scaledBrownianBridgePath σ T x y p) rest)) 0 k
  have hW (u : S) : W u = F (R p,u)+E p*G u := by
    have he := bridgePathWeight_insertNth_linear i rest
      (fun z hz ↦ scaledBrownianBridgePath_eq_prefixTilt hσ hm T x y p hz) hs htm' u.property
    unfold W F G
    rw [he]
    ring
  intro u v hu hv
  change (∀ w : S, W w ≤ W u) at hu
  change (∀ w : S, W w ≤ W v) at hv
  have he := hp u v
    (fun w ↦ by simpa only [← hW] using hu w)
    (fun w ↦ by simpa only [← hW] using hv w)
  exact (mul_left_cancel₀ (div_ne_zero hσ hm') he)

/-- With independent bridge inputs, all maximizing paths have the same
jump times on any fixed interval ending strictly before the bridge end. -/
theorem ae_bridgeBlockLastPassage_unique_maximizer {k : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {T : ℝ≥0} (x y : Fin (k+1) → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < (T:ℝ)) :
    ∀ᵐ p ∂Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (x i) (y i)),
      ∃! u : Fin (k+2) → ℝ, u ∈ lineEnsembleJumpTimes k s t ∧
        lineEnsembleLastPassage (bridgeBlockLastPassageLines p) 0 k s t =
          lineEnsemblePathWeight (bridgeBlockLastPassageLines p) 0 k u := by
  let μ (i : Fin (k+1)) := scaledBrownianBridgeReferenceMeasure σ T (x i) (y i)
  let (i : Fin (k+1)) : IsProbabilityMeasure (μ i) := inferInstanceAs
    (IsProbabilityMeasure (scaledBrownianBridgeReferenceMeasure σ T (x i) (y i)))
  have h (i : Fin (k+1)) : ∀ᵐ p ∂Measure.pi μ, BridgeLastPassageClockAgree s t i p := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ C(ℝ≥0,ℝ)) i
    have hMP := (measurePreserving_piFinSuccAbove μ i).symm
    have hM := (measurableSet_bridgeLastPassageClockAgree s t i).preimage e.symm.measurable
    have hAE : ∀ᵐ q ∂(μ i).prod (Measure.pi fun j ↦ μ (i.succAbove j)),
        BridgeLastPassageClockAgree s t i (e.symm q) := by
      apply (Measure.ae_prod_iff_ae_ae hM).mpr
      apply (Measure.ae_ae_comm hM).mpr
      exact Eventually.of_forall fun rest ↦ ae_bridgeLastPassageClockAgree_one s t i hs ht hst hσ (x i) (y i) rest
    rw [← hMP.map_eq]
    exact (ae_map_iff e.symm.measurable.aemeasurable
      (measurableSet_bridgeLastPassageClockAgree s t i)).mpr hAE
  filter_upwards [ae_all_iff.mpr h] with p hp
  obtain ⟨u,hu,hm,hmx⟩ := exists_lineEnsembleLastPassage_maximizer (bridgeBlockLastPassageLines p) 0 k hst
  refine ⟨u,⟨hu,hm⟩,fun v hv ↦ ?_⟩
  apply bridgeLastPassageDuration_injective_on_jumpTimes hv.1 hu
  intro i
  exact hp i ⟨v,hv.1⟩ ⟨u,hu⟩
    (fun w ↦ (hmx w w.property).trans_eq (hm.symm.trans hv.2)) (fun w ↦ hmx w w.property)

end HalfSpaceKPZ.Polymer
