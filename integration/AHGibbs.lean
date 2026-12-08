import HalfSpaceKPZ.Polymer.AHGibbsExterior
import AHReferenceLaws

/-! # Gibbs resampling in the six-vertex coordinates -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

open SixVertexJams.LineEnsemble

private def unitWindowTime (T : ℝ≥0) (t : AHUnitTime) : Iic T :=
  ⟨T*t.val.toNNReal,mul_le_of_le_one_right T.property
    (show t.val.toNNReal ≤ (1 : ℝ≥0) from Real.toNNReal_le_iff_le_coe.mpr
      (by simpa only [NNReal.coe_one] using t.property.2))⟩

private theorem unitWindowTime_surjective {T : ℝ≥0} (hT : 0 < T) :
    Function.Surjective (unitWindowTime T) := by
  intro s
  let u : ℝ≥0 := s.val/T
  have hu : u ≤ 1 := (div_le_one hT).mpr s.property
  refine ⟨⟨(u:ℝ),u.property,by exact_mod_cast hu⟩,Subtype.ext ?_⟩
  change T*((u:ℝ).toNNReal) = s.val
  rw [Real.toNNReal_coe,mul_comm]
  exact div_mul_cancel₀ _ hT.ne'

private def unitWindow (T : ℝ≥0) (f : C(Iic T,ℝ)) : AHUnitPath :=
  f.comp ⟨unitWindowTime T,
    (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtypeVal)).subtype_mk _⟩

private def unitBlock (m : ℕ) (T : ℝ≥0) (f : AiryTopBlockWindow m T) : Block m :=
  fun i ↦ unitWindow T (f i)

private theorem measurable_unitBlock (m : ℕ) (T : ℝ≥0) : Measurable (unitBlock m T) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.measurable_iff_eval.mpr
    (fun t ↦ ContinuousMap.measurable_eval (unitWindowTime T t))).comp (measurable_pi_apply i)

private def inverseUnitWindowTime (T : ℝ≥0) (hT : 0 < T) : C(Iic T,AHUnitTime) :=
  ⟨fun t ↦ ⟨(t.val:ℝ)/(T:ℝ),by positivity,
    (div_le_one (by exact_mod_cast hT)).mpr (by exact_mod_cast t.property)⟩,
    ((NNReal.continuous_coe.comp continuous_subtypeVal).div_const (T:ℝ)).subtype_mk _⟩

private def inverseUnitBlock (m : ℕ) (T : ℝ≥0) (hT : 0 < T) (g : Block m) :
    AiryTopBlockWindow m T :=
  fun i ↦ (g i).comp (inverseUnitWindowTime T hT)

private theorem measurable_inverseUnitBlock (m : ℕ) (T : ℝ≥0) (hT : 0 < T) :
    Measurable (inverseUnitBlock m T hT) :=
  Measurable.of_eval fun i ↦ ((ContinuousMap.continuous_precomp
    (inverseUnitWindowTime T hT)).measurable).comp (measurable_pi_apply i)

private theorem inverseUnitBlock_leftInverse (m : ℕ) (T : ℝ≥0) (hT : 0 < T) :
    Function.LeftInverse (inverseUnitBlock m T hT) (unitBlock m T) := by
  intro g
  funext i
  ext s
  simp only [inverseUnitBlock,unitBlock,unitWindow,ContinuousMap.comp_apply]
  congr 1
  apply Subtype.ext
  change T*((s.val:ℝ)/(T:ℝ)).toNNReal = s.val
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  apply NNReal.eq
  rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity),mul_comm,div_mul_cancel₀ _ hT'.ne']

private def unitBridgeFamily (m : ℕ) (T : ℝ≥0) (f : BrownianBridgeFamily (m+1)) : Block m :=
  fun i ↦ ahUnitReadout T (f i)

private theorem measurable_unitBridgeFamily (m : ℕ) (T : ℝ≥0) :
    Measurable (unitBridgeFamily m T) :=
  Measurable.of_eval fun i ↦ (measurable_ahUnitReadout T).comp (measurable_pi_apply i)

private theorem unitBlock_restrict (m : ℕ) (T : ℝ≥0) :
    unitBlock m T ∘ brownianBridgeWindowRestrict T = unitBridgeFamily m T := by
  funext f i
  ext t
  simp [unitBlock,unitWindow,unitBridgeFamily,brownianBridgeWindowRestrict,ahUnitReadout]
  rfl

private theorem unitBlock_extraction (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    unitBlock m T ∘ airyConsecutiveBlockWindow u m a T = extractBlock a (a+(T:ℝ)) u m := by
  funext f i
  ext t
  simp only [Function.comp_apply,unitBlock,unitWindow,airyConsecutiveBlockWindow,
    airyTopBlockWindow,ContinuousMap.comp_apply,extractBlock,physicalTime_apply]
  change f (u+i.val) (a+((T*t.val.toNNReal:ℝ≥0):ℝ)) =
    f (u+i.val) (a+(a+(T:ℝ)-a)*t.val)
  rw [NNReal.coe_mul,Real.coe_toNNReal _ t.property.1,add_sub_cancel_left]

private def adjacentUpperCount : ℕ → ℕ
  | 0 => 0
  | _+1 => 1

private def adjacentBridgeParameters (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    AiryConsecutiveBlockExterior u m a T → BrownianBridgeBandParameters (m+1) 1 (adjacentUpperCount u) :=
  match u with
  | 0 => airyConsecutiveBlockBandParameters 0 m a T
  | u+1 => airyConsecutiveBlockNearestParameters u m a T

private theorem adjacent_bridge_kernel (u m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (v : AiryConsecutiveBlockExterior u m a T) :
    airyConsecutiveBlockNearestBridgeKernel u m a hT v =
      (brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT
        (adjacentBridgeParameters u m a T v)).map (brownianBridgeWindowRestrict T) := by
  cases u
  · exact airyConsecutiveBlockBridgeKernel_apply 0 m a hT v
  · exact airyConsecutiveBlockNearestBridgeKernel_apply_succ _ m a hT v

private theorem adjacentBridgeParameters_start (u m : ℕ) (a : ℝ) (T : ℝ≥0) (f : Ensemble)
    (i : Fin (m+1)) :
    (adjacentBridgeParameters u m a T (airyConsecutiveBlockExterior u m a T f)).1 i =
      f (u+i.val) a := by
  cases u <;> simp [adjacentBridgeParameters,airyConsecutiveBlockNearestParameters,
    airyConsecutiveBlockBandParameters,brownianBridgeBandBlockParameters,
    airyConsecutiveBlockExterior,airyTopBlockExterior,airyTopBlockBridgeParameters,
    airyConsecutiveBlockIndex_inside]

private theorem adjacentBridgeParameters_end (u m : ℕ) (a : ℝ) (T : ℝ≥0) (f : Ensemble)
    (i : Fin (m+1)) :
    (adjacentBridgeParameters u m a T (airyConsecutiveBlockExterior u m a T f)).2.1 i =
      f (u+i.val) (a+(T:ℝ)) := by
  cases u <;> simp [adjacentBridgeParameters,airyConsecutiveBlockNearestParameters,
    airyConsecutiveBlockBandParameters,brownianBridgeBandBlockParameters,
    airyConsecutiveBlockExterior,airyTopBlockExterior,airyTopBlockBridgeParameters,
    airyConsecutiveBlockIndex_inside]

private theorem adjacentBridgeParameters_lower (u m : ℕ) (a : ℝ) (T : ℝ≥0) (f : Ensemble)
    (j : Fin 1) (t : ℝ≥0) :
    (adjacentBridgeParameters u m a T (airyConsecutiveBlockExterior u m a T f)).2.2.1 j t =
      f (u+m+1) (a+(t:ℝ)) := by
  have hj : j = ⟨0,by decide⟩ := Fin.ext (by omega)
  rw [hj]
  cases u <;> rfl

private theorem adjacentBridgeParameters_upper (u m : ℕ) (a : ℝ) (T : ℝ≥0) (f : Ensemble)
    (j : Fin (adjacentUpperCount u)) (t : ℝ≥0) (ht : t ≤ T) :
    (adjacentBridgeParameters u m a T (airyConsecutiveBlockExterior u m a T f)).2.2.2 j t =
      f (u-1) (a+(t:ℝ)) := by
  cases u with
  | zero => exact j.elim0
  | succ u =>
    change (airyConsecutiveBlockBandParameters (u+1) m a T
      (airyConsecutiveBlockExterior (u+1) m a T f)).2.2.2 (Fin.last u) t = _
    rw [airyConsecutiveBlockBandParameters_upper _ _ _ _ _ _ _ ht]
    rfl

private theorem physicalTime_eq_unitWindowTime (a : ℝ) (T : ℝ≥0) (t : AHUnitTime) :
    physicalTime a (a+(T:ℝ)) t = a+((unitWindowTime T t).val:ℝ) := by
  change a+(a+(T:ℝ)-a)*t.val = a+((T*t.val.toNNReal:ℝ≥0):ℝ)
  rw [NNReal.coe_mul,Real.coe_toNNReal _ t.property.1,add_sub_cancel_left]

private theorem map_unitBridgeFamily_reference (u m : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (f : Ensemble) :
    (brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hT
      (adjacentBridgeParameters u m a T (airyConsecutiveBlockExterior u m a T f))).map
      (unitBridgeFamily m T) = blockBridgeMeasure 2 a (a+(T:ℝ)) u m f := by
  let p := adjacentBridgeParameters u m a T (airyConsecutiveBlockExterior u m a T f)
  rw [brownianBridgeFamilyReferenceKernel_apply_pi]
  change (Measure.pi fun i ↦ scaledBrownianBridgeReferenceMeasure (Real.sqrt 2) T (p.1 i)
    (p.2.1 i)).map (fun g i ↦ ahUnitReadout T (g i)) = _
  rw [Measure.pi_map_pi (fun _ ↦ (measurable_ahUnitReadout T).aemeasurable)]
  simp_rw [map_ahUnitReadout_scaledBrownianBridgeReferenceMeasure (Real.sqrt 2)
    (Real.sqrt_pos.2 (by norm_num)) hT,ahBrownianUnitBridgeLaw_eq_sixVertex]
  have hA : affineBridgeBlock 2 a (a+(T:ℝ)) u m f =
      (fun g i ↦ ahAffineUnitBridge (Real.sqrt 2) T (p.1 i) (p.2.1 i) (g i)) := by
    funext g i
    ext t
    simp only [affineBridgeBlock,add_apply,smul_apply,smul_eq_mul,ahAffineUnitBridge,
      ContinuousMap.coe_mk,SixVertexJams.Brownian.unitChord_apply,p,
      adjacentBridgeParameters_start,adjacentBridgeParameters_end,add_sub_cancel_left]
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),mul_assoc,mul_comm (t.val)]
  rw [blockBridgeMeasure,hA,Measure.pi_map_pi
    (fun i ↦ (measurable_ahAffineUnitBridge _ _ _ _).aemeasurable)]

private theorem preimage_unitBridgeFamily_accepts (u m : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (f : Ensemble) :
    let p := adjacentBridgeParameters u m a T (airyConsecutiveBlockExterior u m a T f)
    unitBridgeFamily m T ⁻¹' {g | AcceptsBlock a (a+(T:ℝ)) u m f g} =
      brownianBridgeBandEvent T p.2.2.1 p.2.2.2 := by
  intro p
  ext g
  have hSurj := unitWindowTime_surjective hT
  change AcceptsBlock a (a+(T:ℝ)) u m f (unitBridgeFamily m T g) ↔
    g ∈ brownianBridgeBandEvent T p.2.2.1 p.2.2.2
  have hE (i : Fin (m+1)) (t : AHUnitTime) :
      unitBridgeFamily m T g i t = g i (unitWindowTime T t).val := rfl
  constructor
  · rintro ⟨hOrder,hLower,hUpper⟩
    have hFull (s : ℝ≥0) (hs : s ≤ T) : StrictAnti (fun i ↦ g i s) := by
      obtain ⟨t,ht⟩ := hSurj ⟨s,hs⟩
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      simpa only [hE,congrArg Subtype.val ht] using hOrder i t
    refine ⟨fun i j hij s hs ↦ hFull s hs hij,?_ ,?_⟩
    · intro i j s hs
      obtain ⟨t,ht⟩ := hSurj ⟨s,hs⟩
      have h1 : f (u+m+1) (a+(s:ℝ)) < g (Fin.last m) s := by
        simpa only [hE,physicalTime_eq_unitWindowTime,congrArg Subtype.val ht] using hLower t
      rw [adjacentBridgeParameters_lower]
      exact h1.trans_le ((hFull s hs).antitone (Fin.le_last i))
    · intro i j s hs
      obtain ⟨t,ht⟩ := hSurj ⟨s,hs⟩
      have hu : 0 < u := by cases u with
        | zero => exact j.elim0
        | succ u => omega
      have h1 : g 0 s < f (u-1) (a+(s:ℝ)) := by
        simpa only [hE,physicalTime_eq_unitWindowTime,congrArg Subtype.val ht] using hUpper hu t
      rw [adjacentBridgeParameters_upper _ _ _ _ _ _ _ hs]
      exact ((hFull s hs).antitone (Fin.zero_le i)).trans_lt h1
  · rintro ⟨hOrder,hLower,hUpper⟩
    refine ⟨fun i t ↦ hOrder i.castSucc i.succ Fin.castSucc_lt_succ _ (unitWindowTime T t).property,?_ ,?_⟩
    · intro t
      have hh := hLower (Fin.last m) 0 _ (unitWindowTime T t).property
      rw [adjacentBridgeParameters_lower] at hh
      simpa only [hE,physicalTime_eq_unitWindowTime] using hh
    · intro hu t
      cases u with
      | zero => exact (Nat.not_lt_zero _ hu).elim
      | succ u =>
        have hh := hUpper 0 (⟨0,by change 0 < 1; decide⟩ : Fin (adjacentUpperCount (u+1))) _ (unitWindowTime T t).property
        rw [adjacentBridgeParameters_upper _ _ _ _ _ _ _ (unitWindowTime T t).property] at hh
        simpa only [hE,physicalTime_eq_unitWindowTime] using hh

private theorem measurable_adjacentBridgeParameters (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (adjacentBridgeParameters u m a T) := by
  cases u
  · exact measurable_airyConsecutiveBlockBandParameters _ _ _ _
  · exact measurable_airyConsecutiveBlockNearestParameters _ _ _ _

private theorem adjacencyBand_pos (u m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (f : Ensemble) (hf : ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) :
    let p := adjacentBridgeParameters u m a T (airyConsecutiveBlockExterior u m a T f)
    0 < brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hT p
      (brownianBridgeBandEvent T p.2.2.1 p.2.2.2) := by
  intro p
  let g (i : Fin (m+1)) : C(ℝ≥0,ℝ) :=
    (f (u+i.val)).comp ⟨fun s ↦ a+(s:ℝ),by fun_prop⟩
  refine brownianBridgeFamilyReferenceKernel_band_pos_of_template
    (Real.sqrt_pos.2 (by norm_num)) hT p g (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · simp [g,p,adjacentBridgeParameters_start]
  · exact (adjacentBridgeParameters_end u m a T f i).symm
  · refine ⟨fun i j hij t _ ↦ hf (a+(t:ℝ)) (Nat.add_lt_add_left hij u),?_,?_⟩
    · intro i j t _
      rw [adjacentBridgeParameters_lower]
      exact hf (a+(t:ℝ)) (by have := i.isLt; omega)
    · intro i j t ht
      rw [adjacentBridgeParameters_upper _ _ _ _ _ _ _ ht]
      have hu : 0 < u := by cases u with
        | zero => exact j.elim0
        | succ u => omega
      exact hf (a+(t:ℝ)) (by omega)

private theorem avoidanceBlockMeasure_eq_if_readout (u m : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (f : Ensemble) :
    let v := airyConsecutiveBlockExterior u m a T f
    let p := adjacentBridgeParameters u m a T v
    let R := brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hT p
    let A := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
    avoidanceBlockMeasure 2 a (a+(T:ℝ)) u m f =
      if R A = 0 then 0 else
        (airyConsecutiveBlockNearestBridgeKernel u m a hT v).map (unitBlock m T) := by
  intro v p R A
  let C := {g | AcceptsBlock a (a+(T:ℝ)) u m f g}
  have mC : MeasurableSet C := (isOpen_acceptsBlock _ _ _ _ _).measurableSet
  have mF := measurable_unitBridgeFamily m T
  have hC : unitBridgeFamily m T ⁻¹' C = A := preimage_unitBridgeFamily_accepts u m a hT f
  have hR : blockBridgeMeasure 2 a (a+(T:ℝ)) u m f = R.map (unitBridgeFamily m T) :=
    (map_unitBridgeFamily_reference u m a hT f).symm
  change ((blockBridgeMeasure 2 a (a+(T:ℝ)) u m f) C)⁻¹ •
      (blockBridgeMeasure 2 a (a+(T:ℝ)) u m f).restrict C = _
  rw [hR,Measure.map_apply mF mC,Measure.restrict_map mF mC,hC]
  by_cases h0 : R A = 0
  · rw [if_pos h0,Measure.restrict_eq_zero.mpr h0,Measure.map_zero,smul_zero]
  · rw [if_neg h0,adjacent_bridge_kernel,Measure.map_map (measurable_unitBlock m T)
      (measurable_brownianBridgeWindowRestrict T),unitBlock_restrict]
    unfold brownianAvoidingBridgeFamilyKernel
    change _ = (brownianAvoidingBridgeFamilyLaw (Real.sqrt 2) hT p).map _
    unfold brownianAvoidingBridgeFamilyLaw
    change _ = (if R A = 0 then R else (R A)⁻¹ • R.restrict A).map _
    rw [if_neg h0,Measure.map_smul _ mF.aemeasurable]

private theorem measurable_upstream_avoidanceBlockMeasure (u m : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) {D : Set (Block m)} (mD : MeasurableSet D) :
    Measurable[exteriorSigma u m a (a+(T:ℝ)),inferInstance]
      (fun f ↦ avoidanceBlockMeasure 2 a (a+(T:ℝ)) u m f D) := by
  let E := airyConsecutiveBlockExterior u m a T
  let P := adjacentBridgeParameters u m a T
  let R := brownianBridgeFamilyReferenceKernel (n := m+1) (l := 1) (u := adjacentUpperCount u)
    (Real.sqrt 2) hT
  let W := jointBrownianBridgeBandEvent (n := m+1) (l := 1) (u := adjacentUpperCount u) T
  let K := airyConsecutiveBlockNearestBridgeKernel u m a hT
  have hMass : Measurable (fun v ↦ R (P v) (Prod.mk (P v) ⁻¹' W)) :=
    (Kernel.measurable_kernel_prodMk_left (isOpen_jointBrownianBridgeBandEvent T).measurableSet).comp
      (measurable_adjacentBridgeParameters u m a T)
  have hEval : Measurable (fun v ↦ (K v) (unitBlock m T ⁻¹' D)) :=
    K.measurable_coe (mD.preimage (measurable_unitBlock m T))
  have hF : Measurable (fun v ↦ if R (P v) (Prod.mk (P v) ⁻¹' W) = 0 then 0
      else (K v) (unitBlock m T ⁻¹' D)) :=
    Measurable.ite (measurableSet_eq_fun hMass measurable_const) measurable_const hEval
  have he : (fun f ↦ avoidanceBlockMeasure 2 a (a+(T:ℝ)) u m f D) =
      (fun v ↦ if R (P v) (Prod.mk (P v) ⁻¹' W) = 0 then 0
      else (K v) (unitBlock m T ⁻¹' D)) ∘ E := by
    funext f
    rw [avoidanceBlockMeasure_eq_if_readout u m a hT f]
    change (if R (P (E f)) (Prod.mk (P (E f)) ⁻¹' W) = 0 then 0 else
      (K (E f)).map (unitBlock m T)) D =
        if R (P (E f)) (Prod.mk (P (E f)) ⁻¹' W) = 0 then 0 else (K (E f)) (unitBlock m T ⁻¹' D)
    by_cases h : R (P (E f)) (Prod.mk (P (E f)) ⁻¹' W) = 0
    · rw [if_pos h,if_pos h]
      simp
    · rw [if_neg h,if_neg h,Measure.map_apply (measurable_unitBlock m T) mD]
  rw [he]
  change Measurable[rankedBlockExteriorSigma u m a (a+(T:ℝ)),inferInstance] _
  rw [← comap_airyConsecutiveBlockExterior_eq_rankedBlockExteriorSigma]
  exact hF.comp (measurable_iff_comap_le.mpr le_rfl)

/-- The strict ordering and nearest-neighbor Gibbs hypotheses for the KPZ
clusters give the exact diffusion-two Gibbs property in the six-vertex library. -/
theorem hasBrownianGibbs_two_of_nearestBlockGibbs {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hOrder : ∀ᵐ f ∂μ, ∀ t : ℝ, StrictAnti (fun i : ℕ ↦ f i t))
    (hGibbs : HasVarianceTwoNearestBlockGibbs μ) :
    HasBrownianGibbs 2 μ := by
  refine ⟨by norm_num,hOrder.mono (fun f hf i t ↦ hf t (Nat.lt_succ_self i)),?_⟩
  intro a b u m hab
  let T := (b-a).toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hab)
  have hb : b = a+(T:ℝ) := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]; ring
  rw [hb]
  have hPos := hOrder.mono fun f hf ↦ adjacencyBand_pos u m a hT f hf
  constructor
  · filter_upwards [hPos] with f hf
    let D := {g | AcceptsBlock a (a+(T:ℝ)) u m f g}
    rw [← map_unitBridgeFamily_reference u m a hT f,
      Measure.map_apply (measurable_unitBridgeFamily m T) (isOpen_acceptsBlock _ _ _ _ _).measurableSet,
      preimage_unitBridgeFamily_accepts u m a hT]
    exact hf
  · intro D mD
    refine ⟨measurable_upstream_avoidanceBlockMeasure u m a hT mD,fun B mB ↦ ?_⟩
    have hI := (hGibbs.integrated u m a hT (mD.preimage (measurable_unitBlock m T))).2 B mB
    rw [← Set.preimage_comp,unitBlock_extraction] at hI
    refine hI.trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (s := B) hPos] with f hf
    rw [avoidanceBlockMeasure_eq_if_readout u m a hT f,if_neg hf.ne',
      Measure.map_apply (measurable_unitBlock m T) mD]

/-- The formulations of the Gibbs property agree on probability laws with
strictly ordered paths. -/
theorem hasBrownianGibbs_two_iff_nearestBlockGibbs {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hOrder : ∀ᵐ f ∂μ, ∀ t : ℝ, StrictAnti (fun i : ℕ ↦ f i t)) :
    HasBrownianGibbs 2 μ ↔ HasVarianceTwoNearestBlockGibbs μ := by
  refine ⟨?_, hasBrownianGibbs_two_of_nearestBlockGibbs hOrder⟩
  intro hGibbs u m a T hT
  have hab : a < a+(T:ℝ) := lt_add_of_pos_right a (by exact_mod_cast hT)
  let E := airyConsecutiveBlockExterior u m a T
  let W := airyConsecutiveBlockWindow u m a T
  let K := airyConsecutiveBlockNearestBridgeKernel u m a hT
  have mE : Measurable E := measurable_airyConsecutiveBlockExterior u m a T
  have mW : Measurable W := measurable_airyConsecutiveBlockWindow u m a T
  have hPos := hOrder.mono fun f hf ↦ adjacencyBand_pos u m a hT f hf
  change (μ.map fun f ↦ (E f,W f)) = (μ.map E).compProd K
  apply Measure.ext_prod
  intro B A mB mA
  rw [Measure.map_apply (mE.prodMk mW) (mB.prod mA),
    Measure.compProd_apply_prod mB mA,setLIntegral_map mB (K.measurable_coe mA) mE]
  let D := inverseUnitBlock m T hT ⁻¹' A
  have mD : MeasurableSet D := mA.preimage (measurable_inverseUnitBlock m T hT)
  have hD : unitBlock m T ⁻¹' D = A := by
    rw [← Set.preimage_comp,(inverseUnitBlock_leftInverse m T hT).id]
    exact Set.preimage_id
  have hB' : MeasurableSet[exteriorSigma u m a (a+(T:ℝ))] (E ⁻¹' B) := by
    change MeasurableSet[rankedBlockExteriorSigma u m a (a+(T:ℝ))] (E ⁻¹' B)
    rw [← comap_airyConsecutiveBlockExterior_eq_rankedBlockExteriorSigma]
    exact ⟨B,mB,rfl⟩
  have hI := ((hGibbs.2.2 a (a+(T:ℝ)) u m hab).2 D mD).2 (E ⁻¹' B) hB'
  rw [← unitBlock_extraction,Set.preimage_comp,hD] at hI
  refine hI.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (s := E ⁻¹' B) hPos] with f hf
  rw [avoidanceBlockMeasure_eq_if_readout u m a hT f,if_neg hf.ne',
    Measure.map_apply (measurable_unitBlock m T) mD,hD]

end HalfSpaceKPZ.Polymer
