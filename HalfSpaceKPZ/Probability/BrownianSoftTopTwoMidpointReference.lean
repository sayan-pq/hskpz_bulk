module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeMidpointReference
public import HalfSpaceKPZ.Probability.GaussianMeanDifference

/-! # Independent common midpoint reference for the top-two soft redraw -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

abbrev TopTwoMidpointResidual := (C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)) × ℝ

private def residualMeasure (σ : ℝ) (T : ℝ≥0) (p : BrownianCompactOneLowerParameters 1 T)
    (i : Fin 2) : Measure C(ℝ≥0,ℝ) :=
  brownianPathLaw.map (brownianBridgeMidpointResidual T (p.1.1 i/σ) (p.1.2 i/σ))

/-- The residual paths and their half-difference midpoint are independent
of the common Gaussian midpoint coordinate. -/
@[expose] def topTwoMidpointResidualMeasure (σ : ℝ) (T : ℝ≥0)
    (p : BrownianCompactOneLowerParameters 1 T) : Measure TopTwoMidpointResidual :=
  ((brownianPathLaw.map (brownianBridgeMidpointResidual T (p.1.1 0/σ) (p.1.2 0/σ))).prod
    (brownianPathLaw.map (brownianBridgeMidpointResidual T (p.1.1 1/σ) (p.1.2 1/σ)))).prod
    (gaussianReal 0 ((T/4)/2))

@[expose] def topTwoMidpointPath (σ : ℝ) (T : ℝ≥0) (z : TopTwoMidpointResidual × ℝ) :
    BrownianBridgeFamily 2 :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ C(ℝ≥0,ℝ))).symm
    (brownianBridgeFromMidpoint σ T (z.1.1.1,z.2+z.1.2),
     brownianBridgeFromMidpoint σ T (z.1.1.2,z.2-z.1.2))

theorem measurable_topTwoMidpointPath (σ : ℝ) (T : ℝ≥0) :
    Measurable (topTwoMidpointPath σ T) :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ C(ℝ≥0,ℝ))).symm.measurable.comp
    (((measurable_brownianBridgeFromMidpoint _ _).comp (measurable_fst.fst.fst.prodMk
      (measurable_snd.add measurable_fst.snd))).prodMk
      ((measurable_brownianBridgeFromMidpoint _ _).comp (measurable_fst.fst.snd.prodMk
        (measurable_snd.sub measurable_fst.snd))))

private theorem measurePreserving_unshuffle {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (η : Measure C) (ρ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite η] [SFinite ρ] :
    MeasurePreserving (fun p : (A × B) × (C × D) ↦ ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ.prod ν).prod (η.prod ρ)) ((μ.prod η).prod (ν.prod ρ)) := by
  let h₁ := measurePreserving_prodAssoc μ ν (η.prod ρ)
  let h₂ := (MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ν η ρ).symm MeasurableEquiv.prodAssoc)
  let h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := η)).prod (MeasurePreserving.id ρ))
  let h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc η ν ρ)
  let h₅ := (measurePreserving_prodAssoc μ η (ν.prod ρ)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

private theorem compactTopTwoReference_eq_commonMidpoint (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianCompactOneLowerParameters 1 T) :
    (brownianCompactOneLowerReference 1 σ hT p).map (brownianBridgeWindowRestrict T) =
      ((topTwoMidpointResidualMeasure σ T p).prod (gaussianReal 0 ((T/4)/2))).map
        (brownianBridgeWindowRestrict T ∘ topTwoMidpointPath σ T) := by
  let Y := C(ℝ≥0,ℝ)
  let Y₀ := C(Iic T,ℝ)
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Y)
  let e₀ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Y₀)
  let R := brownianCompactOneLowerReference 1 σ hT p
  let D := brownianBridgeWindowRestrict (ι := Fin 2) T
  let D₀ (q : Y) := q.restrict (Iic T)
  let γ := gaussianReal 0 (T/4)
  let γ₂ := gaussianReal 0 ((T/4)/2)
  let ρ₀ := residualMeasure σ T p 0
  let ρ₁ := residualMeasure σ T p 1
  let α (i : Fin 2) := scaledBrownianBridgeReferenceMeasure σ T (p.1.1 i) (p.1.2 i)
  let Q := D₀ ∘ brownianBridgeFromMidpoint σ T
  let U (q : (Y × ℝ) × (Y × ℝ)) := ((q.1.1,q.2.1),(q.1.2,q.2.2))
  let V (q : ℝ × ℝ) := ((q.1+q.2)/2,(q.1-q.2)/2)
  let G (q : (Y × Y) × (ℝ × ℝ)) : TopTwoMidpointResidual × ℝ := ((q.1,q.2.2),q.2.1)
  let mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  let mD₀ : Measurable D₀ := (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable
  let mQ : Measurable Q := mD₀.comp (measurable_brownianBridgeFromMidpoint _ _)
  let mF := mD.comp (measurable_topTwoMidpointPath σ T)
  have hR : R.map e = (α 0).prod (α 1) := by
    have hπ : R = Measure.pi α := by
      unfold R
      rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi]
      rfl
    rw [hπ]
    exact (measurePreserving_piFinTwo α).map_eq
  have hC₀ : (α 0).map D₀ = (ρ₀.prod γ).map Q :=
    map_scaledBrownianBridgeReferenceMeasure_restrict_midpoint hT σ _ _
  have hC₁ : (α 1).map D₀ = (ρ₁.prod γ).map Q :=
    map_scaledBrownianBridgeReferenceMeasure_restrict_midpoint hT σ _ _
  let _ : IsProbabilityMeasure ρ₀ := by unfold ρ₀ residualMeasure; infer_instance
  let _ : IsProbabilityMeasure ρ₁ := by unfold ρ₁ residualMeasure; infer_instance
  have hU : MeasurePreserving U ((ρ₀.prod γ).prod (ρ₁.prod γ)) ((ρ₀.prod ρ₁).prod (γ.prod γ)) :=
    measurePreserving_unshuffle _ _ _ _
  have mV : Measurable V := by unfold V; fun_prop
  have hV : ((ρ₀.prod ρ₁).prod (γ.prod γ)).map (Prod.map id V) = (ρ₀.prod ρ₁).prod (γ₂.prod γ₂) := by
    rw [← Measure.map_prod_map _ _ measurable_id mV,Measure.map_id]
    exact congrArg ((ρ₀.prod ρ₁).prod) (map_gaussianReal_prod_mean_halfDifference (T/4))
  have hG : MeasurePreserving G ((ρ₀.prod ρ₁).prod (γ₂.prod γ₂)) (((ρ₀.prod ρ₁).prod γ₂).prod γ₂) := by
    exact ((measurePreserving_prodAssoc (ρ₀.prod ρ₁) γ₂ γ₂).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id (ρ₀.prod ρ₁)).prod (Measure.measurePreserving_swap (μ := γ₂) (ν := γ₂)))
  have hμ : ((topTwoMidpointResidualMeasure σ T p).prod γ₂) =
      ((ρ₀.prod γ).prod (ρ₁.prod γ)).map (G ∘ Prod.map id V ∘ U) := by
    change (((ρ₀.prod ρ₁).prod γ₂).prod γ₂) = _
    rw [← Measure.map_map hG.measurable ((measurable_id.prodMap mV).comp hU.measurable),
      ← Measure.map_map (measurable_id.prodMap mV) hU.measurable,hU.map_eq,hV,hG.map_eq]
  apply e₀.measurableEmbedding.map_injective
  change (R.map D).map e₀ = (Measure.map (D ∘ topTwoMidpointPath σ T) ((topTwoMidpointResidualMeasure σ T p).prod γ₂)).map e₀
  rw [Measure.map_map e₀.measurable mD,
    show e₀ ∘ D = Prod.map D₀ D₀ ∘ e from rfl,
    ← Measure.map_map (mD₀.prodMap mD₀) e.measurable,hR,
    ← Measure.map_prod_map _ _ mD₀ mD₀,hC₀,hC₁,Measure.map_prod_map _ _ mQ mQ,
    Measure.map_map e₀.measurable mF,hμ,Measure.map_map (e₀.measurable.comp mF)
      (hG.measurable.comp ((measurable_id.prodMap mV).comp hU.measurable))]
  congr 1
  funext q
  apply Prod.ext
  · change Q q.1 = D₀ (brownianBridgeFromMidpoint σ T
      (q.1.1,(q.1.2+q.2.2)/2+(q.1.2-q.2.2)/2))
    rw [show (q.1.2+q.2.2)/2+(q.1.2-q.2.2)/2 = q.1.2 by ring]
    rfl
  · change Q q.2 = D₀ (brownianBridgeFromMidpoint σ T
      (q.2.1,(q.1.2+q.2.2)/2-(q.1.2-q.2.2)/2))
    rw [show (q.1.2+q.2.2)/2-(q.1.2-q.2.2)/2 = q.2.2 by ring]
    rfl

/-- The two-line exponential weight written in common midpoint coordinates. -/
@[expose] def topTwoCommonMidpointWeight (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters 1 T) (z : TopTwoMidpointResidual × ℝ) : ℝ≥0∞ :=
  brownianSoftBridgeInteraction T H (topTwoMidpointPath σ T z 0) (topTwoMidpointPath σ T z 1) *
    brownianSoftBridgeInteraction T H (topTwoMidpointPath σ T z 1)
      (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0)

theorem measurable_topTwoCommonMidpointWeight (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters 1 T) : Measurable (topTwoCommonMidpointWeight σ T H p) := by
  have m (i : Fin 2) := (measurable_pi_apply i).comp (measurable_topTwoMidpointPath σ T)
  exact ((measurable_brownianSoftBridgeInteraction _ _).comp ((m 0).prodMk (m 1))).mul
    ((measurable_brownianSoftBridgeInteraction _ _).comp ((m 1).prodMk measurable_const))

/-- The exact top-two compact kernel written as a density tilt on the
independent common midpoint and residual coordinates. -/
theorem brownianSoftNearestLowerCompactKernel_topTwo_apply_commonMidpoint (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : BrownianCompactOneLowerParameters 1 T) {S : Set (Fin 2 → C(Iic T,ℝ))} (mS : MeasurableSet S) :
    let μ := (topTwoMidpointResidualMeasure σ T p).prod (gaussianReal 0 ((T/4)/2))
    let W := topTwoCommonMidpointWeight σ T H p
    let F := brownianBridgeWindowRestrict T ∘ topTwoMidpointPath σ T
    brownianSoftNearestLowerCompactKernel 1 σ hT H p S =
      (∫⁻ z, W z ∂μ)⁻¹*(∫⁻ z in F ⁻¹' S, W z ∂μ) := by
  intro μ Z F
  let D := brownianBridgeWindowRestrict (ι := Fin 2) T
  let R := brownianCompactOneLowerReference 1 σ hT p
  let P := brownianCompactOneLowerBandParameters 1 T p
  let W (q : BrownianBridgeFamily 2) := brownianSoftBridgeTopBlockWeight T H (P.2.2.1,q)
  let G := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
  let U (q : Fin 2 → C(Iic T,ℝ)) := brownianSoftBridgeInteraction T H
      (brownianBridgeWindowExtend T q 0) (brownianBridgeWindowExtend T q 1) *
    brownianSoftBridgeInteraction T H (brownianBridgeWindowExtend T q 1) G
  have mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  have mF : Measurable F := mD.comp (measurable_topTwoMidpointPath σ T)
  have mU : Measurable U := by
    have m (i : Fin 2) := (measurable_pi_apply i).comp (measurable_brownianBridgeWindowExtend T)
    exact ((measurable_brownianSoftBridgeInteraction _ _).comp ((m 0).prodMk (m 1))).mul
      ((measurable_brownianSoftBridgeInteraction _ _).comp ((m 1).prodMk measurable_const))
  have hW (q : BrownianBridgeFamily 2) : W q = U (D q) := by
    simp only [W,U,brownianSoftBridgeTopBlockWeight,brownianSoftBridgeChainWeight,
      consecutiveGridProduct,Fin.prod_univ_one,Fin.castSucc_zero,Fin.succ_zero_eq_one]
    exact congrArg₂ (·*·)
      (brownianSoftBridgeInteraction_eq_of_paths_eqOn H (brownianBridgeWindowExtend_restrict_eqOn T q 0)
        (brownianBridgeWindowExtend_restrict_eqOn T q 1))
      (brownianSoftBridgeInteraction_eq_of_paths_eqOn H (brownianBridgeWindowExtend_restrict_eqOn T q 1) (fun _ _ ↦ rfl))
  have hZ (z : TopTwoMidpointResidual × ℝ) : Z z = U (F z) := by
    let q := topTwoMidpointPath σ T z
    exact congrArg₂ (·*·)
      (brownianSoftBridgeInteraction_eq_of_paths_eqOn H (brownianBridgeWindowExtend_restrict_eqOn T q 0)
        (brownianBridgeWindowExtend_restrict_eqOn T q 1))
      (brownianSoftBridgeInteraction_eq_of_paths_eqOn H (brownianBridgeWindowExtend_restrict_eqOn T q 1) (fun _ _ ↦ rfl))
  have hRef : R.map D = μ.map F := compactTopTwoReference_eq_commonMidpoint σ hT p
  have hD : (R.withDensity W).map D = (μ.withDensity Z).map F := by
    rw [map_withDensity_comp_eq mD hRef mU (fun f ↦ (hW f).symm),
      map_withDensity_comp_eq mF rfl mU (fun z ↦ (hZ z).symm)]
  have hInt : (∫⁻ f, W f ∂R) = ∫⁻ z, Z z ∂μ := by
    have h := congrArg (fun ν : Measure (Fin 2 → C(Iic T,ℝ)) ↦ ν univ) hD
    simpa only [Measure.map_apply mD MeasurableSet.univ,Measure.map_apply mF MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using h
  rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map 1 σ hT H hH,
    brownianSoftBridgeBandTopProbability_toMeasure 1 σ hT H hH]
  change ((∫⁻ f, W f ∂brownianBridgeFamilyReferenceKernel σ hT P)⁻¹ •
    (brownianBridgeFamilyReferenceKernel σ hT P).withDensity W).map D S = _
  rw [← brownianCompactOneLowerReference_apply,Measure.map_smul _ mD.aemeasurable,hD,
    smul_apply,smul_eq_mul,hInt,Measure.map_apply mF mS,withDensity_apply _ (mF mS)]

end HalfSpaceKPZ
