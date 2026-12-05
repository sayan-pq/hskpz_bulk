module

public import HalfSpaceKPZ.Polymer.KPZHardRankedRecognition
public import HalfSpaceKPZ.Polymer.AiryBrownianGibbs
public import HalfSpaceKPZ.Polymer.AiryConsecutiveBlockGibbs
import HalfSpaceKPZ.Probability.PrefixProductLaws

/-! # Identifying a hard Gibbs limit as the parabolic Airy path law -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def airyToKPZTopBlockExterior (m : ℕ) (a : ℝ) (T : ℝ≥0)
    (p : AiryTopBlockExterior m a T) : OYSpatialTopBlockExterior m a T :=
  (fun i ↦ ((p.1 i).restrict _,(p.1 i).comp ⟨fun t : Iic T ↦ a+(t.val:ℝ),by fun_prop⟩),p.2)

private theorem measurable_airyToKPZTopBlockExterior (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (airyToKPZTopBlockExterior m a T) := by
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.of_eval
  intro i
  have hi : Measurable (fun p : AiryTopBlockExterior m a T ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact ((ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp hi).prodMk
    ((ContinuousMap.continuous_precomp
      (⟨fun t : Iic T ↦ a+(t.val:ℝ),by fun_prop⟩ : C(Iic T,ℝ))).measurable.comp hi)

private theorem airyTopBlockBridgeKernel_eq_kpzHardKernel (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : AiryTopBlockExterior m a T) :
    airyTopBlockBridgeKernel m a hT p = kpzHardKernel m a hT (airyToKPZTopBlockExterior m a T p) := by
  let R := airyToKPZTopBlockExterior m a T
  let x := airyTopBlockBridgeParameters m a T p
  let q := oySpatialPrefixParameters m 0 a T (prefixProductProjection 1 (R p))
  let y := brownianCompactOneLowerBandParameters m T q
  have mρ := measurable_brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  rw [airyTopBlockBridgeKernel]
  change (((brownianAvoidingBridgeFamilyKernel (√2) hT).comap (airyTopBlockBridgeParameters m a T)
    _).map (brownianBridgeWindowRestrict T)) p = _
  rw [Kernel.map_apply _ mρ,Kernel.comap_apply,
    kpzHardKernel_apply_eq_prefix m 0 a hT,kpzHardPrefixKernel_apply]
  have hHard := congrArg ProbabilityMeasure.toMeasure
    (brownianHardNearestLowerCompactProbability_eq_map m (√2) hT q)
  rw [brownianHardNearestLowerCompactProbability_toMeasure,ProbabilityMeasure.toMeasure_map] at hHard
  change _ = brownianHardNearestLowerCompactKernel m (√2) hT q
  rw [hHard]
  change (brownianAvoidingBridgeFamilyKernel (√2) hT x).map (brownianBridgeWindowRestrict T) =
    (brownianAvoidingBridgeFamilyKernel (√2) hT y).map (brownianBridgeWindowRestrict T)
  have hRef : brownianBridgeFamilyReferenceKernel (√2) hT x =
      brownianBridgeFamilyReferenceKernel (√2) hT y := by
    rw [brownianBridgeFamilyReferenceKernel_apply,brownianBridgeFamilyReferenceKernel_apply]
    rfl
  have hWall (i : Fin 1) (u : ℝ≥0) (hu : u ≤ T) : x.2.2.1 i u = y.2.2.1 i u := by
    change p.1 0 (a+(u:ℝ)) = p.1 0 (a+((min u T:ℝ≥0):ℝ))
    rw [min_eq_left hu]
  have hA : brownianBridgeBandEvent (n := m+1) T x.2.2.1 x.2.2.2 =
      brownianBridgeBandEvent (n := m+1) T y.2.2.1 y.2.2.2 := by
    ext f
    simp only [brownianBridgeBandEvent,mem_ofPred_eq,Fin.forall_fin_zero]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun h i j u hu ↦ (hWall j u hu).symm.trans_lt (h i j u hu),
        fun h i j u hu ↦ (hWall j u hu).trans_lt (h i j u hu)⟩
  apply congrArg (fun μ : Measure (BrownianBridgeFamily (m+1)) ↦ μ.map (brownianBridgeWindowRestrict T))
  unfold brownianAvoidingBridgeFamilyKernel brownianAvoidingBridgeFamilyLaw
  change (if _ = 0 then _ else _) = (if _ = 0 then _ else _)
  rw [hA,hRef]

/-- The canonical Airy law has the hard Gibbs identities in precisely the
exterior and window coordinates used for scaled KPZ. -/
theorem parabolicAiryRankedPathLaw_kpzHardGibbs (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let E := oySpatialTopBlockExterior m a T
    parabolicAiryRankedPathLaw.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
      (parabolicAiryRankedPathLaw.map E).compProd (kpzHardKernel m a hT) := by
  let E := airyTopBlockExterior m a T
  let I := airyTopBlockWindow m a T
  let R := airyToKPZTopBlockExterior m a T
  let K := airyTopBlockBridgeKernel m a hT
  let K' := kpzHardKernel m a hT
  let J (p : AiryTopBlockExterior m a T × AiryTopBlockWindow m T) := (R p.1,p.2)
  have mE := (continuous_airyTopBlockExterior m a T).measurable
  have mI := (continuous_airyTopBlockWindow m a T).measurable
  have mR := measurable_airyToKPZTopBlockExterior m a T
  have mJ : Measurable J := (mR.comp measurable_fst).prodMk measurable_snd
  have hK (p) : K p = K' (R p) := airyTopBlockBridgeKernel_eq_kpzHardKernel m a hT p
  have : IsMarkovKernel K := by
    constructor
    intro p
    rw [hK p]
    infer_instance
  have h := congrArg (fun ρ : Measure (AiryTopBlockExterior m a T × AiryTopBlockWindow m T) ↦ ρ.map J)
    (parabolicAiryTopBlockBrownianGibbs m a T hT)
  change (parabolicAiryRankedPathLaw.map (fun f ↦ (E f,I f))).map J =
    ((parabolicAiryRankedPathLaw.map E).compProd K).map J at h
  rw [Measure.map_map mJ (mE.prodMk mI),map_compProd_keep_interior_of_factor
    (parabolicAiryRankedPathLaw.map E) mR K K' hK,Measure.map_map mR mE] at h
  exact h

private theorem comap_airyToKPZTopBlockExterior_prod (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    let A := AiryTopBlockExterior m a T × AiryTopBlockWindow m T
    let B := OYSpatialTopBlockExterior m a T × AiryTopBlockWindow m T
    let J (p : A) : B := (airyToKPZTopBlockExterior m a T p.1,p.2)
    MeasurableSpace.comap J inferInstance = (inferInstance : MeasurableSpace A) := by
  intro A B J
  let mA : MeasurableSpace A := inferInstance
  let mB : MeasurableSpace B := inferInstance
  let M := MeasurableSpace.comap J mB
  have mJ : @Measurable A B M mB J := measurable_iff_comap_le.mpr le_rfl
  apply le_antisymm
  · exact ((measurable_airyToKPZTopBlockExterior m a T).comp measurable_fst |>.prodMk
      measurable_snd).comap_le
  have mLower : @Measurable A (ℕ → C(ℝ,ℝ)) M _ (fun p ↦ p.1.1) := by
    refine Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    have mi := (measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp mJ))
    by_cases hx : x ≤ a ∨ a+(T:ℝ) ≤ x
    · exact (ContinuousMap.measurable_eval ⟨x,hx⟩).comp (measurable_fst.comp mi)
    · have hL := not_le.mp (not_or.mp hx).1
      have hR := not_le.mp (not_or.mp hx).2
      let u : ℝ≥0 := ⟨x-a,sub_nonneg.mpr hL.le⟩
      let t : Iic T := ⟨u,by change x-a ≤ (T:ℝ); linarith⟩
      have hEval := (ContinuousMap.measurable_eval t).comp (measurable_snd.comp mi)
      change @Measurable A ℝ M _ (fun p ↦ p.1.1 i (a+(x-a))) at hEval
      rwa [show a+(x-a) = x by ring] at hEval
  have mOutside := measurable_snd.comp (measurable_fst.comp mJ)
  have mWindow := measurable_snd.comp mJ
  have mId : @Measurable A A M mA id := (mLower.prodMk mOutside).prodMk mWindow
  simpa only [MeasurableSpace.comap_id] using mId.comap_le

/-- The compact exterior encoding used for the KPZ hard limit gives
the top-block Gibbs identities with the full exterior lower paths. -/
theorem hasVarianceTwoTopBlockGibbs_of_kpzHardGibbs
    {μ : Measure (ℕ → C(ℝ,ℝ))} [IsProbabilityMeasure μ]
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.map E).compProd (kpzHardKernel m a hT)) : HasVarianceTwoTopBlockGibbs μ := by
  intro m a T hT
  let E := airyTopBlockExterior m a T
  let I := airyTopBlockWindow m a T
  let R := airyToKPZTopBlockExterior m a T
  let K := airyTopBlockBridgeKernel m a hT
  let K' := kpzHardKernel m a hT
  let J (p : AiryTopBlockExterior m a T × AiryTopBlockWindow m T) := (R p.1,p.2)
  have mE := (continuous_airyTopBlockExterior m a T).measurable
  have mI := (continuous_airyTopBlockWindow m a T).measurable
  have mR := measurable_airyToKPZTopBlockExterior m a T
  have mJ : Measurable J := (mR.comp measurable_fst).prodMk measurable_snd
  have hK (p) : K p = K' (R p) := airyTopBlockBridgeKernel_eq_kpzHardKernel m a hT p
  have : IsMarkovKernel K := ⟨fun p ↦ by rw [hK p]; infer_instance⟩
  let ν := μ.map (fun f ↦ (E f,I f))
  let η := (μ.map E).compProd K
  have hMap : ν.map J = η.map J := by
    change (μ.map (fun f ↦ (E f,I f))).map J = ((μ.map E).compProd K).map J
    rw [Measure.map_map mJ (mE.prodMk mI),map_compProd_keep_interior_of_factor (μ.map E) mR K K' hK,
      Measure.map_map mR mE]
    exact hGibbs m a T hT
  change ν = η
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap J inferInstance] s := by
    rw [comap_airyToKPZTopBlockExterior_prod m a T]
    exact hs
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply mJ ht,← Measure.map_apply mJ ht,hMap]

/-- A hard KPZ limit with the exact parabolic Airy top path law is the
canonical parabolic Airy ranked law. -/
theorem eq_parabolicAiryRankedPathLaw_of_hardGibbs_topLaw
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hOrdered : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hTop : μ.toMeasure.map (fun f ↦ f 0) = parabolicAiryRankedPathLaw.map (fun f ↦ f 0)) :
    μ.toMeasure = parabolicAiryRankedPathLaw := by
  let ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) := ⟨parabolicAiryRankedPathLaw,inferInstance⟩
  have hν (x : ℝ) : ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i x) :=
    ae_parabolicAiryRankedPathLaw_strict_order.mono fun _ hf ↦ hf x
  exact congrArg ProbabilityMeasure.toMeasure (eq_of_topCurveLaw_of_kpzHardGibbs hOrdered hν hGibbs
    parabolicAiryRankedPathLaw_kpzHardGibbs hTop)

end HalfSpaceKPZ.Polymer
