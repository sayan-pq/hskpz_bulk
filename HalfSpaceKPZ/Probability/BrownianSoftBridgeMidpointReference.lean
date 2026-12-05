module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeWallOccupation

/-! # Exact normalized midpoint reference for the scalar top soft Gibbs kernel -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The independent residual and midpoint Gaussian reference for a scalar
soft Gibbs bridge. -/
@[expose] def scalarSoftBridgeMidpointDriver (σ : ℝ) (T : ℝ≥0)
    (p : BrownianCompactOneLowerParameters 0 T) : Measure (C(ℝ≥0,ℝ) × ℝ) :=
  (brownianPathLaw.map (brownianBridgeMidpointResidual T (p.1.1 0/σ) (p.1.2 0/σ))).prod
    (gaussianReal 0 (T/4))

/-- Reconstruct the scalar compact bridge from the independent midpoint data. -/
@[expose] def scalarSoftBridgeMidpointPath (σ : ℝ) (T : ℝ≥0) (z : C(ℝ≥0,ℝ) × ℝ) : Fin 1 → C(Iic T,ℝ) :=
  fun _ ↦ (brownianBridgeFromMidpoint σ T z).restrict (Iic T)

theorem measurable_scalarSoftBridgeMidpointPath (σ : ℝ) (T : ℝ≥0) :
    Measurable (scalarSoftBridgeMidpointPath σ T) := Measurable.of_eval fun _ ↦
  (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp
    (measurable_brownianBridgeFromMidpoint σ T)

/-- The midpoint product density before normalization. -/
@[expose] def scalarSoftBridgeMidpointWeight (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters 0 T) (z : C(ℝ≥0,ℝ) × ℝ) : ℝ≥0∞ :=
  brownianSoftBridgeInteraction T H (brownianBridgeFromMidpoint σ T z)
    (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0)

theorem measurable_scalarSoftBridgeMidpointWeight (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters 0 T) :
    Measurable (scalarSoftBridgeMidpointWeight σ T H p) :=
  (measurable_brownianSoftBridgeInteraction _ _).comp
    ((measurable_brownianBridgeFromMidpoint _ _).prodMk measurable_const)

/-- The normalized scalar compact redraw as a weighted midpoint product. -/
theorem brownianSoftNearestLowerCompactKernel_apply_midpoint (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) (p : BrownianCompactOneLowerParameters 0 T)
    {C : Set (Fin 1 → C(Iic T,ℝ))} (mC : MeasurableSet C) :
    let μ := scalarSoftBridgeMidpointDriver σ T p
    let Z := scalarSoftBridgeMidpointWeight σ T H p
    brownianSoftNearestLowerCompactKernel 0 σ hT H p C =
      (∫⁻ z, Z z ∂μ)⁻¹*(∫⁻ z in scalarSoftBridgeMidpointPath σ T ⁻¹' C, Z z ∂μ) := by
  let a := p.1.1 0
  let b := p.1.2 0
  let g := brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2) 0
  let P := brownianCompactOneLowerBandParameters 0 T p
  let R := brownianCompactOneLowerReference 0 σ hT p
  let D := brownianBridgeWindowRestrict (ι := Fin 1) T
  let W (f : BrownianBridgeFamily 1) := brownianSoftBridgeTopBlockWeight T H (P.2.2.1,f)
  let U (f : Fin 1 → C(Iic T,ℝ)) := brownianSoftBridgeInteraction T H (brownianBridgeWindowExtend T f 0) g
  let ρ := brownianPathLaw.map (brownianBridgeMidpointResidual T (a/σ) (b/σ))
  let ν := gaussianReal 0 (T/4)
  let F (z : C(ℝ≥0,ℝ) × ℝ) : Fin 1 → C(Iic T,ℝ) := fun _ ↦ (brownianBridgeFromMidpoint σ T z).restrict (Iic T)
  let Z (z : C(ℝ≥0,ℝ) × ℝ) := U (F z)
  have mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  have mF : Measurable F := Measurable.of_eval fun _ ↦
    (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp
      (measurable_brownianBridgeFromMidpoint σ T)
  have mW : Measurable W := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
  have mU : Measurable U := (measurable_brownianSoftBridgeInteraction _ _).comp ((
    (measurable_pi_apply 0).comp (measurable_brownianBridgeWindowExtend T)).prodMk measurable_const)
  have mZ : Measurable Z := mU.comp mF
  have hWeight (f : BrownianBridgeFamily 1) : W f = U (D f) := by
    unfold W U
    rw [brownianSoftBridgeTopBlockWeight_singleton_eq]
    exact brownianSoftBridgeInteraction_eq_of_paths_eqOn H (brownianBridgeWindowExtend_restrict_eqOn T f 0) (fun _ _ ↦ rfl)
  have hWeightF (z : C(ℝ≥0,ℝ) × ℝ) : Z z = brownianSoftBridgeInteraction T H (brownianBridgeFromMidpoint σ T z) g := by
    let u : BrownianBridgeFamily 1 := fun _ ↦ brownianBridgeFromMidpoint σ T z
    exact brownianSoftBridgeInteraction_eq_of_paths_eqOn H (fun s hs ↦ (brownianBridgeWindowExtend_restrict_eqOn T u 0 hs).symm) (fun _ _ ↦ rfl)
  have hRef : R.map D = (ρ.prod ν).map F := by
    let E (f : BrownianBridgeFamily 1) := f 0
    let r (f : C(ℝ≥0,ℝ)) := f.restrict (Iic T)
    let Dup (f : C(Iic T,ℝ)) : Fin 1 → C(Iic T,ℝ) := fun _ ↦ f
    have mE : Measurable E := measurable_pi_apply 0
    have mr : Measurable r := (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable
    have mDup : Measurable Dup := Measurable.of_eval fun _ ↦ measurable_id
    have hE : R.map E = scaledBrownianBridgeReferenceMeasure σ T a b := by
      unfold R E
      rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi,Measure.pi_map_eval]
      have hEmpty : (Finset.univ.erase (0:Fin 1)) = ∅ := by
        ext j
        have : j = 0 := Subsingleton.elim j 0
        subst j
        simp
      rw [hEmpty,Finset.prod_empty,one_smul]
      rfl
    have hD : D = Dup ∘ r ∘ E := by
      funext f i
      have hi : i = 0 := Subsingleton.elim i 0
      subst i
      rfl
    rw [hD,← Measure.map_map mDup (mr.comp mE),← Measure.map_map mr mE,hE]
    rw [show r = (fun f : C(ℝ≥0,ℝ) ↦ f.restrict (Iic T)) from rfl,
      map_scaledBrownianBridgeReferenceMeasure_restrict_midpoint hT σ a b]
    exact Measure.map_map mDup (mr.comp (measurable_brownianBridgeFromMidpoint σ T))
  have hD : (R.withDensity W).map D = ((ρ.prod ν).withDensity Z).map F := by
    rw [map_withDensity_comp_eq mD hRef mU (fun f ↦ (hWeight f).symm),
      map_withDensity_comp_eq mF rfl mU (fun _ ↦ rfl)]
  have hInt : (∫⁻ f, W f ∂R) = ∫⁻ z, Z z ∂ρ.prod ν := by
    have h := congrArg (fun μ : Measure (Fin 1 → C(Iic T,ℝ)) ↦ μ univ) hD
    simpa only [Measure.map_apply mD MeasurableSet.univ,Measure.map_apply mF MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using h
  let Z₀ := ∫⁻ z, Z z ∂ρ.prod ν
  have hNum : brownianSoftNearestLowerCompactKernel 0 σ hT H p C = Z₀⁻¹*(∫⁻ z in F ⁻¹' C, Z z ∂ρ.prod ν) := by
    rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map 0 σ hT H hH,
      brownianSoftBridgeBandTopProbability_toMeasure 0 σ hT H hH]
    change ((∫⁻ f, W f ∂brownianBridgeFamilyReferenceKernel σ hT P)⁻¹ •
      (brownianBridgeFamilyReferenceKernel σ hT P).withDensity W).map D C = _
    rw [← brownianCompactOneLowerReference_apply,Measure.map_smul _ mD.aemeasurable,hD,
      smul_apply,smul_eq_mul,hInt,Measure.map_apply mF mC,withDensity_apply _ (mF mC)]
  have hZ : Z = scalarSoftBridgeMidpointWeight σ T H p := funext hWeightF
  unfold Z₀ at hNum
  rw [hZ] at hNum
  exact hNum

end HalfSpaceKPZ
