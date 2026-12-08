module

public import HalfSpaceKPZ.Polymer.AiryTopBlockGibbs
public import HalfSpaceKPZ.Probability.BrownianCompactBandBlockResampling
import HalfSpaceKPZ.Polymer.AiryRankedPathStrictness
import HalfSpaceKPZ.Probability.BrownianAvoidingBridgePositivity
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Consecutive Airy block resampling from top-prefix resampling -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The target block has ranks `u` through `u+m`. Encode its full
exterior by the lower paths, the outside-time restrictions of ranks
through `u+m`, and the compact windows of ranks strictly above `u`. -/
abbrev AiryConsecutiveBlockExterior (u m : ℕ) (a : ℝ) (T : ℝ≥0) :=
  AiryTopBlockExterior (u+m) a T × (Fin u ⊕ Fin 0 → C(Iic T,ℝ))

/-- Separate the upper complement of a prefix from the resampled suffix. -/
@[expose] def airyConsecutiveBlockIndex (u m : ℕ) :
    (Fin u ⊕ Fin 0) ⊕ Fin (m+1) ≃ Fin (u+m+1) :=
  ((Equiv.sumEmpty (Fin u) (Fin 0)).sumCongr (Equiv.refl _)).trans finSumFinEquiv

@[simp] theorem airyConsecutiveBlockIndex_upper (u m : ℕ) (i : Fin u) :
    airyConsecutiveBlockIndex u m (.inl (.inl i)) = Fin.castAdd (m+1) i := rfl

@[simp] theorem airyConsecutiveBlockIndex_inside (u m : ℕ) (i : Fin (m+1)) :
    airyConsecutiveBlockIndex u m (.inr i) = Fin.natAdd u i := rfl

/-- Read the compact-window exterior of an arbitrary consecutive Airy block. -/
@[expose] def airyConsecutiveBlockExterior (u m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : AiryConsecutiveBlockExterior u m a T :=
  (airyTopBlockExterior (u+m) a T f,
    fun i ↦ airyTopBlockWindow (u+m) a T f (airyConsecutiveBlockIndex u m (.inl i)))

theorem continuous_airyConsecutiveBlockExterior (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (airyConsecutiveBlockExterior u m a T) :=
  (continuous_airyTopBlockExterior (u+m) a T).prodMk (continuous_pi fun i ↦
    (continuous_apply (airyConsecutiveBlockIndex u m (.inl i))).comp (continuous_airyTopBlockWindow (u+m) a T))

private theorem measurable_airyTopBlockWindow (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (airyTopBlockWindow m a T) :=
  Measurable.of_eval fun i ↦ ((continuous_apply i).comp (continuous_airyTopBlockWindow m a T)).measurable

theorem measurable_airyConsecutiveBlockExterior (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (airyConsecutiveBlockExterior u m a T) := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  exact (continuous_airyTopBlockExterior (u+m) a T).measurable.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (airyConsecutiveBlockIndex u m (.inl i))).comp
      (measurable_airyTopBlockWindow (u+m) a T))

/-- Read the consecutive block on its closed resampling interval. -/
@[expose] def airyConsecutiveBlockWindow (u m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : AiryTopBlockWindow m T :=
  fun i ↦ airyTopBlockWindow (u+m) a T f (airyConsecutiveBlockIndex u m (.inr i))

theorem continuous_airyConsecutiveBlockWindow (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (airyConsecutiveBlockWindow u m a T) :=
  continuous_pi fun i ↦ (continuous_apply (airyConsecutiveBlockIndex u m (.inr i))).comp
    (continuous_airyTopBlockWindow (u+m) a T)

theorem measurable_airyConsecutiveBlockWindow (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (airyConsecutiveBlockWindow u m a T) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply (airyConsecutiveBlockIndex u m (.inr i))).comp (measurable_airyTopBlockWindow (u+m) a T)

/-- Every evaluation on a fully observed upper path is measurable from
the encoded exterior, using the appropriate closed restriction. -/
theorem exists_measurable_airyConsecutiveBlockExterior_eval_upper (u m : ℕ) (a : ℝ) (T : ℝ≥0)
    (i : Fin u) (t : ℝ) :
    ∃ g : AiryConsecutiveBlockExterior u m a T → ℝ, Measurable g ∧
      ∀ f : ℕ → C(ℝ,ℝ), g (airyConsecutiveBlockExterior u m a T f) = f i.val t := by
  by_cases ht : t ≤ a ∨ a+(T:ℝ) ≤ t
  · let s : (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) := ⟨t,ht⟩
    refine ⟨fun v ↦ v.1.2 (Fin.castAdd (m+1) i) s, ?_,fun _ ↦ rfl⟩
    exact (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply _).comp measurable_fst.snd)
  · have hLo := not_le.mp (not_or.mp ht).1
    have hHi := not_le.mp (not_or.mp ht).2
    let s : Iic T := ⟨⟨t-a,sub_nonneg.mpr hLo.le⟩,by
      change t-a ≤ (T:ℝ)
      linarith⟩
    refine ⟨fun v ↦ v.2 (.inl i) s, ?_,?_⟩
    · exact (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply _).comp measurable_snd)
    · intro f
      change f ((airyConsecutiveBlockIndex u m (.inl (.inl i))).val) (a+(t-a)) = f i.val t
      rw [airyConsecutiveBlockIndex_upper]
      congr 1
      ring

/-- The consecutive block bridge kernel uses independent diffusion-two
bridges with the block endpoints, conditioned on ordering and on the
observed paths above and the adjacent path below. -/
@[expose] def airyConsecutiveBlockBridgeKernel (u m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (AiryConsecutiveBlockExterior u m a T) (AiryTopBlockWindow m T) := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  exact ((brownianBridgeBandBlockKernel (airyConsecutiveBlockIndex u m) (Real.sqrt 2) hT).comap
    (Prod.map (airyTopBlockBridgeParameters (u+m) a T) (brownianBridgeWindowExtend T))
    ((continuous_airyTopBlockBridgeParameters (u+m) a T).measurable.prodMap
      (measurable_brownianBridgeWindowExtend T))).map (brownianBridgeWindowRestrict T)

/-- Diffusion-two Brownian Gibbs resampling for every top block. -/
@[expose] def HasVarianceTwoTopBlockGibbs (μ : Measure (ℕ → C(ℝ,ℝ))) : Prop :=
  ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
    μ.map (fun f ↦ (airyTopBlockExterior m a T f,airyTopBlockWindow m a T f)) =
      (μ.map (airyTopBlockExterior m a T)).compProd (airyTopBlockBridgeKernel m a hT)

/-- Diffusion-two Brownian Gibbs resampling for every consecutive block. -/
@[expose] def HasVarianceTwoConsecutiveBlockGibbs (μ : Measure (ℕ → C(ℝ,ℝ))) : Prop :=
  ∀ (u m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
    μ.map (fun f ↦ (airyConsecutiveBlockExterior u m a T f,
      airyConsecutiveBlockWindow u m a T f)) =
      (μ.map (airyConsecutiveBlockExterior u m a T)).compProd
        (airyConsecutiveBlockBridgeKernel u m a hT)

/-- The deterministic-window Gibbs property of the parabolic Airy ensemble. -/
@[expose] def ParabolicAiryConsecutiveBlockBrownianGibbs : Prop :=
  HasVarianceTwoConsecutiveBlockGibbs parabolicAiryRankedPathLaw

/-- A strictly ordered path realization supplies compatible pins and a
continuous witness for positive hard-bridge acceptance. -/
theorem ae_airyTopBlockExterior_acceptance_ne_zero {μ : Measure (ℕ → C(ℝ,ℝ))}
    (hOrder : ∀ᵐ f ∂μ, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) (m : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) :
    ∀ᵐ v ∂μ.map (airyTopBlockExterior m a T),
      brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hT (airyTopBlockBridgeParameters m a T v)
        (brownianBridgeBandEvent T (airyTopBlockBridgeParameters m a T v).2.2.1
          (airyTopBlockBridgeParameters m a T v).2.2.2) ≠ 0 := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  have mExt := (continuous_airyTopBlockExterior m a T).measurable
  have mR := (continuous_airyTopBlockBridgeParameters m a T).measurable
  have mA : Measurable (fun p : BrownianBridgeBandParameters (m+1) 1 0 ↦
      brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hT p (brownianBridgeBandEvent T p.2.2.1 p.2.2.2)) :=
    Kernel.measurable_kernel_prodMk_left (isOpen_jointBrownianBridgeBandEvent T).measurableSet
  apply (ae_map_iff mExt.aemeasurable ((mA.comp mR) (measurableSet_singleton 0)).compl).2
  filter_upwards [hOrder] with f hf
  let g : BrownianBridgeFamily (m+1) := fun i ↦ (f i.val).comp
    ⟨fun t : ℝ≥0 ↦ a+(t:ℝ),by fun_prop⟩
  apply ne_of_gt (brownianBridgeFamilyReferenceKernel_band_pos_of_template
    (Real.sqrt_pos.2 (by norm_num)) hT (airyTopBlockBridgeParameters m a T (airyTopBlockExterior m a T f)) g ?_ ?_ ?_)
  · intro i
    change f i.val (a+(0:ℝ)) = f i.val a
    rw [add_zero]
  · intro i
    rfl
  · refine ⟨fun i j hij t _ ↦ ?_,fun i j t _ ↦ ?_,fun _ j ↦ j.elim0⟩
    · exact hf (a+(t:ℝ)) hij
    · change f (m+1) (a+(t:ℝ)) < f i.val (a+(t:ℝ))
      exact hf _ i.isLt

/-- A strictly ordered ensemble with the top-block identities has the
hard Gibbs identities on all consecutive blocks. -/
theorem hasVarianceTwoConsecutiveBlockGibbs_of_top
    {μ : Measure (ℕ → C(ℝ,ℝ))} [IsProbabilityMeasure μ]
    (hOrder : ∀ᵐ f ∂μ, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x))
    (hTop : HasVarianceTwoTopBlockGibbs μ) : HasVarianceTwoConsecutiveBlockGibbs μ := by
  intro u m a T hT
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let X := AiryTopBlockExterior (u+m) a T
  let ν := μ.map (airyTopBlockExterior (u+m) a T)
  let F : X × AiryTopBlockWindow (u+m) T → AiryConsecutiveBlockExterior u m a T × AiryTopBlockWindow m T :=
    fun v ↦ ((v.1,fun i ↦ v.2 (airyConsecutiveBlockIndex u m (.inl i))),
      fun i ↦ v.2 (airyConsecutiveBlockIndex u m (.inr i)))
  have mRead : Measurable (fun f ↦ (airyTopBlockExterior (u+m) a T f,airyTopBlockWindow (u+m) a T f)) :=
    (continuous_airyTopBlockExterior (u+m) a T).measurable.prodMk
      (measurable_airyTopBlockWindow (u+m) a T)
  have mF : Measurable F := (measurable_fst.prodMk (Measurable.of_eval fun _ ↦
    (measurable_pi_apply _).comp measurable_snd)).prodMk
      (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (continuous_airyTopBlockExterior (u+m) a T).measurable.aemeasurable).2 inferInstance
  have hSplit := brownianAvoidingBridgeFamilyKernel_nested_block_resampling_compact ν (airyConsecutiveBlockIndex u m)
    (he := by intro i j h; simpa using (Nat.add_lt_add_left (show i.val < j.val from h) u))
    (hu := by
      intro i j
      simp only [airyConsecutiveBlockIndex_upper,airyConsecutiveBlockIndex_inside]
      exact i.isLt.trans_le (Nat.le_add_right _ _))
    (hl := fun i ↦ i.elim0) (airyTopBlockBridgeParameters (u+m) a T)
    (continuous_airyTopBlockBridgeParameters (u+m) a T).measurable (Real.sqrt 2) hT
    (ae_airyTopBlockExterior_acceptance_ne_zero hOrder (u+m) a hT)
  change (ν.compProd (airyTopBlockBridgeKernel (u+m) a hT)).map F =
    ((ν.compProd (airyTopBlockBridgeKernel (u+m) a hT)).map F).fst ⊗ₘ
      airyConsecutiveBlockBridgeKernel u m a hT at hSplit
  rw [← hTop (u+m) a T hT,Measure.map_map mF mRead] at hSplit
  change μ.map (fun f ↦ (airyConsecutiveBlockExterior u m a T f,
    airyConsecutiveBlockWindow u m a T f)) =
      (μ.map (fun f ↦ (airyConsecutiveBlockExterior u m a T f,
        airyConsecutiveBlockWindow u m a T f))).fst ⊗ₘ airyConsecutiveBlockBridgeKernel u m a hT at hSplit
  rw [Measure.fst,Measure.map_map measurable_fst
    ((measurable_airyConsecutiveBlockExterior u m a T).prodMk
      (measurable_airyConsecutiveBlockWindow u m a T))] at hSplit
  exact hSplit

/-- The top-prefix Airy law gives the consecutive-block Airy law. -/
theorem parabolicAiryConsecutiveBlockBrownianGibbs_of_top
    (hTop : ParabolicAiryTopBlockBrownianGibbs) : ParabolicAiryConsecutiveBlockBrownianGibbs :=
  hasVarianceTwoConsecutiveBlockGibbs_of_top ae_parabolicAiryRankedPathLaw_strict_order hTop


/-- Full lower paths, full upper paths and the outside-time restrictions
of the resampled ranks. -/
abbrev AiryConsecutiveBlockFullExterior (u m : ℕ) (a : ℝ) (T : ℝ≥0) :=
  (ℕ → C(ℝ,ℝ)) × (Fin u → C(ℝ,ℝ)) ×
    (Fin (m+1) → C((Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ),ℝ))

/-- The full-path exterior data for the target block. -/
@[expose] def airyConsecutiveBlockFullExterior (u m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : AiryConsecutiveBlockFullExterior u m a T :=
  (fun i ↦ f (u+m+1+i),fun i ↦ f i.val,
    fun i ↦ (f (u+i.val)).restrict (Iic a ∪ Ici (a+(T:ℝ))))

/-- The compact encoding observes exactly the same sigma-algebra as
the full exterior paths and selected ranks' outside-time restrictions. -/
theorem comap_airyConsecutiveBlockExterior_eq_full (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    MeasurableSpace.comap (airyConsecutiveBlockExterior u m a T) inferInstance =
      MeasurableSpace.comap (airyConsecutiveBlockFullExterior u m a T) inferInstance := by
  let W : Set ℝ := Iic a ∪ Ici (a+(T:ℝ))
  let : LocallyCompactSpace W := (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let d : C(Iic T,ℝ) := ⟨fun t ↦ a+((t.val:ℝ≥0):ℝ),by fun_prop⟩
  let P : AiryConsecutiveBlockFullExterior u m a T → AiryConsecutiveBlockExterior u m a T :=
    fun v ↦ ((v.1,Fin.addCases (m := u) (n := m+1) (fun i ↦ (v.2.1 i).restrict W) v.2.2),
      fun i ↦ i.elim (fun j ↦ (v.2.1 j).comp d) Fin.elim0)
  have mRestrict : Measurable (fun f : C(ℝ,ℝ) ↦ f.restrict W) :=
    (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable
  have mComp : Measurable (fun f : C(ℝ,ℝ) ↦ f.comp d) :=
    (ContinuousMap.continuous_precomp d).measurable
  have mP : Measurable P := by
    refine (measurable_fst.prodMk (Measurable.of_eval fun j ↦ ?_)).prodMk
      (Measurable.of_eval fun j ↦ ?_)
    · refine Fin.addCases (m := u) (n := m+1) (fun i ↦ ?_) (fun i ↦ ?_) j
      · simp only [Fin.addCases_left]
        exact mRestrict.comp ((measurable_pi_apply i).comp measurable_snd.fst)
      · simp only [Fin.addCases_right]
        exact (measurable_pi_apply i).comp measurable_snd.snd
    · rcases j with j | j
      · exact mComp.comp ((measurable_pi_apply j).comp measurable_snd.fst)
      · exact j.elim0
  have hP : P ∘ airyConsecutiveBlockFullExterior u m a T = airyConsecutiveBlockExterior u m a T := by
    funext f
    refine Prod.ext (Prod.ext rfl (funext fun i ↦ ?_)) (funext fun i ↦ ?_)
    · refine Fin.addCases (m := u) (n := m+1) (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp [P,airyConsecutiveBlockFullExterior,airyConsecutiveBlockExterior,airyTopBlockExterior,W]
      · simp [P,airyConsecutiveBlockFullExterior,airyConsecutiveBlockExterior,airyTopBlockExterior,W]
    · rcases i with i | i
      · rfl
      · exact i.elim0
  apply le_antisymm
  · rw [← hP,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono mP.comap_le
  · let E := airyConsecutiveBlockExterior u m a T
    let mE : MeasurableSpace (AiryConsecutiveBlockExterior u m a T) := inferInstance
    let mX : MeasurableSpace (AiryConsecutiveBlockFullExterior u m a T) := inferInstance
    change MeasurableSpace.comap (airyConsecutiveBlockFullExterior u m a T) mX ≤ MeasurableSpace.comap E mE
    let M := MeasurableSpace.comap E mE
    have mEnc : @Measurable _ _ M mE E := measurable_iff_comap_le.mpr (show M ≤ M from le_rfl)
    have mLo : @Measurable _ _ M MeasurableSpace.pi (fun f : ℕ → C(ℝ,ℝ) ↦ fun i : ℕ ↦ f (u+m+1+i)) :=
      Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst.fst).comp mEnc
    have mUp : @Measurable _ _ M _ (fun f : ℕ → C(ℝ,ℝ) ↦ fun i : Fin u ↦ f i.val) := by
      refine Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
      obtain ⟨g,mg,hg⟩ := exists_measurable_airyConsecutiveBlockExterior_eval_upper u m a T i t
      have h : g ∘ E = fun f : ℕ → C(ℝ,ℝ) ↦ f i.val t := funext hg
      rw [← h]
      exact mg.comp mEnc
    have mOut : @Measurable _ _ M _
        (fun f : ℕ → C(ℝ,ℝ) ↦ fun i : Fin (m+1) ↦ (f (u+i.val)).restrict W) :=
      Measurable.of_eval fun i ↦ ((measurable_pi_apply (Fin.natAdd u i)).comp measurable_fst.snd).comp mEnc
    have mFull : @Measurable _ _ M mX (airyConsecutiveBlockFullExterior u m a T) :=
      mLo.prodMk (mUp.prodMk mOut)
    exact mFull.comap_le

@[expose] def airyConsecutiveBlockBandParameters (u m : ℕ) (a : ℝ) (T : ℝ≥0)
    (v : AiryConsecutiveBlockExterior u m a T) : BrownianBridgeBandParameters (m+1) 1 u :=
  brownianBridgeBandBlockParameters (airyConsecutiveBlockIndex u m)
    (airyTopBlockBridgeParameters (u+m) a T v.1) (brownianBridgeWindowExtend T v.2)

theorem measurable_airyConsecutiveBlockBandParameters (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (airyConsecutiveBlockBandParameters u m a T) := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  exact (measurable_brownianBridgeBandBlockParameters (airyConsecutiveBlockIndex u m)).comp
    ((continuous_airyTopBlockBridgeParameters (u+m) a T).measurable.prodMap
      (measurable_brownianBridgeWindowExtend T))

theorem airyConsecutiveBlockBandParameters_upper (u m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) (i : Fin u) (t : ℝ≥0) (ht : t ≤ T) :
    (airyConsecutiveBlockBandParameters u m a T (airyConsecutiveBlockExterior u m a T f)).2.2.2 i t =
      f i.val (a+(t:ℝ)) := by
  change (airyConsecutiveBlockBandParameters u m a T (airyConsecutiveBlockExterior u m a T f)).2.2.2
    (Fin.castAdd 0 i) t = _
  simp only [airyConsecutiveBlockBandParameters,brownianBridgeBandBlockParameters,Fin.addCases_left,
    brownianBridgeWindowExtend,airyConsecutiveBlockExterior,ContinuousMap.comp_apply,
    airyTopBlockWindow,airyConsecutiveBlockIndex_upper,Fin.val_castAdd]
  change f i.val (a+((min t T : ℝ≥0):ℝ)) = _
  rw [min_eq_left ht]

@[expose] def airyConsecutiveBlockNearestParameters (u m : ℕ) (a : ℝ) (T : ℝ≥0)
    (v : AiryConsecutiveBlockExterior (u+1) m a T) : BrownianBridgeBandParameters (m+1) 1 1 :=
  let p := airyConsecutiveBlockBandParameters (u+1) m a T v
  (p.1,p.2.1,p.2.2.1,fun _ ↦ p.2.2.2 (Fin.last u))

theorem measurable_airyConsecutiveBlockNearestParameters (u m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (airyConsecutiveBlockNearestParameters u m a T) := by
  have h := measurable_airyConsecutiveBlockBandParameters (u+1) m a T
  exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply (Fin.last u)).comp h.snd.snd.snd)))

/-- The usual nearest-neighbor kernel for arbitrary consecutive blocks.
A top block has no upper barrier. -/
@[expose] def airyConsecutiveBlockNearestBridgeKernel (u m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (AiryConsecutiveBlockExterior u m a T) (AiryTopBlockWindow m T) :=
  match u with
  | 0 => airyConsecutiveBlockBridgeKernel 0 m a hT
  | u+1 => ((brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT).comap
        (airyConsecutiveBlockNearestParameters u m a T)
        (measurable_airyConsecutiveBlockNearestParameters u m a T)).map (brownianBridgeWindowRestrict T)

theorem airyConsecutiveBlockBridgeKernel_apply (u m : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (v : AiryConsecutiveBlockExterior u m a T) :
    airyConsecutiveBlockBridgeKernel u m a hT v =
      (brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT
        (airyConsecutiveBlockBandParameters u m a T v)).map (brownianBridgeWindowRestrict T) := by
  rw [airyConsecutiveBlockBridgeKernel, Kernel.map_apply _ (measurable_brownianBridgeWindowRestrict T),
    Kernel.comap_apply,brownianBridgeBandBlockKernel_apply]
  rfl

theorem airyConsecutiveBlockNearestBridgeKernel_apply_succ (u m : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (v : AiryConsecutiveBlockExterior (u+1) m a T) :
    airyConsecutiveBlockNearestBridgeKernel (u+1) m a hT v =
      (brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT
        (airyConsecutiveBlockNearestParameters u m a T v)).map (brownianBridgeWindowRestrict T) := by
  rw [airyConsecutiveBlockNearestBridgeKernel, Kernel.map_apply _ (measurable_brownianBridgeWindowRestrict T),
    Kernel.comap_apply]

private instance (u m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (airyConsecutiveBlockBridgeKernel u m a hT) := by
  unfold airyConsecutiveBlockBridgeKernel
  apply Kernel.IsMarkovKernel.map _ (measurable_brownianBridgeWindowRestrict T)

instance (u m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (airyConsecutiveBlockNearestBridgeKernel u m a hT) := by
  cases u
  · rw [airyConsecutiveBlockNearestBridgeKernel]
    infer_instance
  · unfold airyConsecutiveBlockNearestBridgeKernel
    apply Kernel.IsMarkovKernel.map _ (measurable_brownianBridgeWindowRestrict T)

private theorem ae_airyConsecutiveBlockBridgeKernel_eq_nearest {μ : Measure (ℕ → C(ℝ,ℝ))}
    (hOrder : ∀ᵐ f ∂μ, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x))
    (u m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    airyConsecutiveBlockBridgeKernel u m a hT =ᵐ[μ.map
      (airyConsecutiveBlockExterior u m a T)] airyConsecutiveBlockNearestBridgeKernel u m a hT := by
  cases u with
  | zero =>
    rw [airyConsecutiveBlockNearestBridgeKernel]
  | succ u =>
    let e := airyConsecutiveBlockExterior (u+1) m a T
    let U (v : AiryConsecutiveBlockExterior (u+1) m a T) :=
      (airyConsecutiveBlockBandParameters (u+1) m a T v).2.2.2
    let A : Set (BrownianBridgeFamily (u+1)) := brownianBridgeBandEvent T
      (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0)
    have mA : MeasurableSet A := measurableSet_brownianBridgeBandEvent T _ _
    have mU : Measurable U := (measurable_airyConsecutiveBlockBandParameters (u+1) m a T).snd.snd.snd
    have hUpper : ∀ᵐ v ∂μ.map e, U v ∈ A := by
      apply (ae_map_iff (measurable_airyConsecutiveBlockExterior (u+1) m a T).aemeasurable
        (mU mA)).2
      filter_upwards [hOrder] with f hf
      refine ⟨fun i j hij t ht ↦ ?_,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
      dsimp only [U,e]
      rw [airyConsecutiveBlockBandParameters_upper _ _ _ _ _ _ _ ht,
        airyConsecutiveBlockBandParameters_upper _ _ _ _ _ _ _ ht]
      exact hf (a+(t:ℝ)) hij
    filter_upwards [hUpper] with v hv
    rw [airyConsecutiveBlockBridgeKernel_apply,airyConsecutiveBlockNearestBridgeKernel_apply_succ]
    apply congrArg (Measure.map (brownianBridgeWindowRestrict T))
    let p := airyConsecutiveBlockBandParameters (u+1) m a T v
    exact brownianAvoidingBridgeFamilyKernel_eq_dominant_walls (Real.sqrt 2) hT p.1 p.2.1
      p.2.2.1 p.2.2.2 id (fun _ : Fin 1 ↦ Fin.last u)
      (fun j ↦ ⟨j,fun _ _ ↦ le_rfl⟩) (fun j ↦ ⟨0,fun t ht ↦ by
        have h : StrictAnti (fun i ↦ U v i t) := fun i j hij ↦ hv.1 i j hij t ht
        exact h.antitone (Fin.le_last j)⟩)

/-- Consecutive-block Gibbs resampling with just the adjacent exterior walls. -/
@[expose] def HasVarianceTwoNearestBlockGibbs (μ : Measure (ℕ → C(ℝ,ℝ))) : Prop :=
  ∀ (u m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
    μ.map (fun f ↦ (airyConsecutiveBlockExterior u m a T f,
      airyConsecutiveBlockWindow u m a T f)) =
      (μ.map (airyConsecutiveBlockExterior u m a T)).compProd
        (airyConsecutiveBlockNearestBridgeKernel u m a hT)

/-- In a strictly ordered ensemble the closest upper curve enforces all upper constraints. -/
theorem hasVarianceTwoNearestBlockGibbs_of_consecutive {μ : Measure (ℕ → C(ℝ,ℝ))}
    (hOrder : ∀ᵐ f ∂μ, ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : HasVarianceTwoConsecutiveBlockGibbs μ) : HasVarianceTwoNearestBlockGibbs μ :=
  fun u m a T hT ↦ (hGibbs u m a T hT).trans
    (Measure.compProd_congr (ae_airyConsecutiveBlockBridgeKernel_eq_nearest hOrder u m a hT))

/-- Top-prefix resampling implies the usual nearest-neighbor Gibbs law
of every consecutive rank block of the parabolic Airy ensemble. -/
theorem parabolicAiryConsecutiveBlockNearestBrownianGibbs_of_top
    (hTop : ParabolicAiryTopBlockBrownianGibbs) (u m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    parabolicAiryRankedPathLaw.map (fun f ↦ (airyConsecutiveBlockExterior u m a T f,
      airyConsecutiveBlockWindow u m a T f)) =
      (parabolicAiryRankedPathLaw.map (airyConsecutiveBlockExterior u m a T)).compProd
        (airyConsecutiveBlockNearestBridgeKernel u m a hT) :=
  hasVarianceTwoNearestBlockGibbs_of_consecutive ae_parabolicAiryRankedPathLaw_strict_order
    (parabolicAiryConsecutiveBlockBrownianGibbs_of_top hTop) u m a T hT

end HalfSpaceKPZ.Polymer
