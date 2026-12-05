module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeMidpointReference
public import HalfSpaceKPZ.Probability.GaussianFiniteMean
import HalfSpaceKPZ.Probability.BrownianBridgePrefixMixture
import HalfSpaceKPZ.Probability.BrownianSoftBridgeWallOccupation

/-! # Common midpoint coordinates for a finite soft Gibbs block -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology BigOperators

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

abbrev BrownianBlockMidpointResidual (m : ℕ) := BrownianBridgeFamily (m+1) × (Fin (m+1) → ℝ)

/-- The independent bridge residuals and the centered vector of midpoint fluctuations. -/
@[expose] def brownianBlockMidpointResidualMeasure (m : ℕ) (σ : ℝ) (T : ℝ≥0)
    (p : BrownianCompactOneLowerParameters m T) : Measure (BrownianBlockMidpointResidual m) :=
  (Measure.pi (fun i ↦ brownianPathLaw.map
    (brownianBridgeMidpointResidual T (p.1.1 i/σ) (p.1.2 i/σ)))).prod
    ((Measure.pi (fun _ : Fin (m+1) ↦ gaussianReal 0 (T/4))).map
      (fun x i ↦ x i-gaussianVectorMean m x))

theorem isProbabilityMeasure_brownianBlockMidpointResidualMeasure (m : ℕ) (σ : ℝ) (T : ℝ≥0)
    (p : BrownianCompactOneLowerParameters m T) :
    IsProbabilityMeasure (brownianBlockMidpointResidualMeasure m σ T p) := by
  unfold brownianBlockMidpointResidualMeasure
  have mD : Measurable (fun x : Fin (m+1) → ℝ ↦ fun i ↦ x i-gaussianVectorMean m x) := by
    unfold gaussianVectorMean
    fun_prop
  let _ : IsProbabilityMeasure ((Measure.pi (fun _ : Fin (m+1) ↦ gaussianReal 0 (T/4))).map
      (fun x i ↦ x i-gaussianVectorMean m x)) :=
    (Measure.isProbabilityMeasure_map_iff mD.aemeasurable).mpr inferInstance
  infer_instance

/-- Reconstruct every reference bridge from its residual, relative midpoint
and the one common midpoint coordinate. -/
@[expose] def brownianBlockMidpointPaths (m : ℕ) (σ : ℝ) (T : ℝ≥0)
    (z : BrownianBlockMidpointResidual m × ℝ) : BrownianBridgeFamily (m+1) :=
  fun i ↦ brownianBridgeFromMidpoint σ T (z.1.1 i,z.2+z.1.2 i)

theorem measurable_brownianBlockMidpointPaths (m : ℕ) (σ : ℝ) (T : ℝ≥0) :
    Measurable (brownianBlockMidpointPaths m σ T) :=
  Measurable.of_eval fun i ↦ (measurable_brownianBridgeFromMidpoint _ _).comp
    (((measurable_pi_apply i).comp measurable_fst.fst).prodMk
      (measurable_snd.add ((measurable_pi_apply i).comp measurable_fst.snd)))

/-- The free bridge family on a compact window splits into an independent
Gaussian common midpoint and the residual data at every finite width. -/
theorem map_brownianCompactOneLowerReference_commonMidpoint (m : ℕ) (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianCompactOneLowerParameters m T) :
    (brownianCompactOneLowerReference m σ hT p).map (brownianBridgeWindowRestrict T) =
      ((brownianBlockMidpointResidualMeasure m σ T p).prod (gaussianReal 0 ((T/4)/((m:ℝ≥0)+1)))).map
        (brownianBridgeWindowRestrict T ∘ brownianBlockMidpointPaths m σ T) := by
  let ι := Fin (m+1)
  let Y := C(ℝ≥0,ℝ)
  let Y₀ := C(Iic T,ℝ)
  let D := brownianBridgeWindowRestrict (ι := ι) T
  let D₀ (f : Y) := f.restrict (Iic T)
  let α (i : ι) := scaledBrownianBridgeReferenceMeasure σ T (p.1.1 i) (p.1.2 i)
  let ρ (i : ι) := brownianPathLaw.map (brownianBridgeMidpointResidual T (p.1.1 i/σ) (p.1.2 i/σ))
  let γ := gaussianReal 0 (T/4)
  let γ₀ := gaussianReal 0 ((T/4)/((m:ℝ≥0)+1))
  let Q := D₀ ∘ brownianBridgeFromMidpoint σ T
  let J (z : (ι → Y) × (ι → ℝ)) (i : ι) := (z.1 i,z.2 i)
  let V (x : ι → ℝ) := (fun i ↦ x i-gaussianVectorMean m x,gaussianVectorMean m x)
  let M := ((Measure.pi ρ).prod (Measure.pi fun _ : ι ↦ γ))
  let A (z : (ι → Y) × ((ι → ℝ) × ℝ)) : BrownianBlockMidpointResidual m × ℝ := ((z.1,z.2.1),z.2.2)
  let F := D ∘ brownianBlockMidpointPaths m σ T
  let _ (i : ι) : IsProbabilityMeasure (ρ i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_brownianBridgeMidpointResidual T _ _).aemeasurable).mpr inferInstance
  let _ (i : ι) : IsProbabilityMeasure ((α i).map D₀) := by
    change IsProbabilityMeasure ((scaledBrownianBridgeReferenceMeasure _ _ _ _).map _)
    have mD₀ : Measurable D₀ := (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable
    exact (Measure.isProbabilityMeasure_map_iff mD₀.aemeasurable).mpr inferInstance
  have mD₀ : Measurable D₀ := (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable
  have mQ : Measurable Q := mD₀.comp (measurable_brownianBridgeFromMidpoint _ _)
  have mJ : Measurable J := Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)
  have mV : Measurable V := by unfold V gaussianVectorMean; fun_prop
  have mF : Measurable F := (measurable_brownianBridgeWindowRestrict T).comp
    (measurable_brownianBlockMidpointPaths _ _ _)
  have hR : brownianCompactOneLowerReference m σ hT p = Measure.pi α := by
    rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply_pi]
    rfl
  have hQ (i : ι) : (α i).map D₀ = ((ρ i).prod γ).map Q :=
    map_scaledBrownianBridgeReferenceMeasure_restrict_midpoint hT σ _ _
  let _ (i : ι) : IsProbabilityMeasure (((ρ i).prod γ).map Q) :=
    (Measure.isProbabilityMeasure_map_iff mQ.aemeasurable).mpr inferInstance
  have hRef : (brownianCompactOneLowerReference m σ hT p).map D =
      M.map (fun z : (ι → Y) × (ι → ℝ) ↦ fun i ↦ Q (J z i)) := by
    rw [hR,show D = (fun q : ι → Y ↦ fun i ↦ D₀ (q i)) from rfl,Measure.pi_map_pi (fun _ ↦ mD₀.aemeasurable)]
    simp_rw [hQ]
    rw [← Measure.pi_map_pi (fun _ ↦ mQ.aemeasurable),← map_piProduct_join ρ (fun _ : ι ↦ γ)]
    exact Measure.map_map (Measurable.of_eval fun i ↦ mQ.comp (measurable_pi_apply i)) mJ
  have hV : M.map (Prod.map id V) = (Measure.pi ρ).prod ((Measure.pi fun _ : ι ↦ γ).map
      (fun x i ↦ x i-gaussianVectorMean m x) |>.prod γ₀) := by
    rw [← Measure.map_prod_map _ _ measurable_id mV,Measure.map_id]
    exact congrArg ((Measure.pi ρ).prod) (map_gaussianReal_pi_centered_mean m (T/4))
  have hA : MeasurePreserving A ((Measure.pi ρ).prod ((Measure.pi fun _ : ι ↦ γ).map
      (fun x i ↦ x i-gaussianVectorMean m x) |>.prod γ₀))
      ((brownianBlockMidpointResidualMeasure m σ T p).prod γ₀) := by
    let ν := (Measure.pi fun _ : ι ↦ γ).map (fun x i ↦ x i-gaussianVectorMean m x)
    have mν : Measurable (fun x : ι → ℝ ↦ fun i ↦ x i-gaussianVectorMean m x) := measurable_fst.comp mV
    let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mν.aemeasurable).mpr inferInstance
    exact (measurePreserving_prodAssoc (Measure.pi ρ) ν γ₀).symm MeasurableEquiv.prodAssoc
  rw [hRef,← hA.map_eq,← hV,Measure.map_map hA.measurable (measurable_id.prodMap mV),
    Measure.map_map mF (hA.measurable.comp (measurable_id.prodMap mV))]
  congr 1
  funext z i
  change Q (z.1 i,z.2 i) = Q (z.1 i,gaussianVectorMean m z.2+(z.2 i-gaussianVectorMean m z.2))
  rw [add_sub_cancel]

/-- The soft Gibbs weight in common midpoint coordinates. -/
@[expose] def brownianBlockCommonMidpointWeight (m : ℕ) (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters m T) (z : BrownianBlockMidpointResidual m × ℝ) : ℝ≥0∞ :=
  brownianSoftBridgeTopBlockWeight T H
    (brownianBridgeWindowExtend T (fun _ : Fin 1 ↦ p.2),brownianBlockMidpointPaths m σ T z)

theorem measurable_brownianBlockCommonMidpointWeight (m : ℕ) (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianCompactOneLowerParameters m T) : Measurable (brownianBlockCommonMidpointWeight m σ T H p) :=
  (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    (measurable_const.prodMk (measurable_brownianBlockMidpointPaths _ _ _))

private theorem commonShiftTent_interaction_eq {T : ℝ≥0} (H : C(ℝ,ℝ))
    (f g u : C(ℝ≥0,ℝ)) :
    brownianSoftBridgeInteraction T H (f+u) (g+u) = brownianSoftBridgeInteraction T H f g := by
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  have e (t : ℝ) : (g+u) t.toNNReal-(f+u) t.toNNReal = g t.toNNReal-f t.toNNReal := by
    rw [add_apply,add_apply]
    ring
  simp_rw [e]

theorem blockMidpointPaths_shift_tent (m : ℕ) (σ : ℝ) (T : ℝ≥0)
    (r : BrownianBlockMidpointResidual m) (x δ : ℝ) (i : Fin (m+1)) :
    brownianBlockMidpointPaths m σ T (r,x+δ) i = brownianBlockMidpointPaths m σ T (r,x) i +
      (σ*δ) • brownianBridgeMidpointTent T := by
  ext t
  change σ*(r.1 i t+(x+δ+r.2 i)*brownianBridgeMidpointTent T t) =
    σ*(r.1 i t+(x+r.2 i)*brownianBridgeMidpointTent T t)+σ*δ*brownianBridgeMidpointTent T t
  ring

theorem commonMidpointChainWeight_shift (m : ℕ) (σ : ℝ) (T : ℝ≥0) (H : C(ℝ,ℝ))
    (r : BrownianBlockMidpointResidual m) (x δ : ℝ) :
    brownianSoftBridgeChainWeight T H (brownianBlockMidpointPaths m σ T (r,x+δ)) =
      brownianSoftBridgeChainWeight T H (brownianBlockMidpointPaths m σ T (r,x)) := by
  unfold brownianSoftBridgeChainWeight consecutiveGridProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [blockMidpointPaths_shift_tent,blockMidpointPaths_shift_tent,commonShiftTent_interaction_eq]

/-- Under the residual law, the mean midpoint height equals the mean pinned
chord plus the common Gaussian displacement. -/
theorem ae_brownianBlockMidpointPaths_midpointMean (m : ℕ) (σ : ℝ) (hσ : σ ≠ 0)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianCompactOneLowerParameters m T) :
    ∀ᵐ r ∂brownianBlockMidpointResidualMeasure m σ T p, ∀ x : ℝ,
      gaussianVectorMean m (fun i ↦ brownianBlockMidpointPaths m σ T (r,x) i (T/2)) =
        (gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2+σ*x := by
  let ρ := brownianBlockMidpointResidualMeasure m σ T p
  let R (i : Fin (m+1)) := brownianPathLaw.map (brownianBridgeMidpointResidual T (p.1.1 i/σ) (p.1.2 i/σ))
  let μ := Measure.pi fun _ : Fin (m+1) ↦ gaussianReal 0 (T/4)
  let D (x : Fin (m+1) → ℝ) (i : Fin (m+1)) := x i-gaussianVectorMean m x
  have mD : Measurable D := Measurable.of_eval fun i ↦
    (measurable_pi_apply i).sub (continuous_gaussianVectorMean m).measurable
  let _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff mD.aemeasurable).mpr inferInstance
  have hR (i : Fin (m+1)) : ∀ᵐ r ∂R i, r (T/2) = (p.1.1 i/σ+p.1.2 i/σ)/2 := by
    rw [ae_map_iff (measurable_brownianBridgeMidpointResidual T _ _).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
    exact ae_of_all _ (brownianBridgeMidpointResidual_at_midpoint hT _ _)
  have hRes (i : Fin (m+1)) : ∀ᵐ r ∂ρ, r.1 i (T/2) = (p.1.1 i/σ+p.1.2 i/σ)/2 := by
    change ∀ᵐ r ∂(Measure.pi R).prod (μ.map D), _
    exact measurePreserving_fst.quasiMeasurePreserving.ae ((measurePreserving_eval R i).quasiMeasurePreserving.ae (hR i))
  have hD : ∀ᵐ z ∂μ.map D, gaussianVectorMean m z = 0 := by
    rw [ae_map_iff mD.aemeasurable (measurableSet_eq_fun (continuous_gaussianVectorMean m).measurable measurable_const)]
    exact ae_of_all _ (gaussianVectorMean_centered m)
  have hSum : ∀ᵐ r ∂ρ, gaussianVectorMean m r.2 = 0 := by
    change ∀ᵐ r ∂(Measure.pi R).prod (μ.map D), _
    exact measurePreserving_snd.quasiMeasurePreserving.ae hD
  filter_upwards [ae_all_iff.mpr hRes,hSum] with r hr hsum
  intro x
  have hVal (i : Fin (m+1)) :
      brownianBlockMidpointPaths m σ T (r,x) i (T/2) = (p.1.1 i+p.1.2 i)/2+σ*(x+r.2 i) := by
    change σ*(r.1 i (T/2)+(x+r.2 i)*brownianBridgeMidpointTent T (T/2)) = _
    rw [hr i,brownianBridgeMidpointTent_at_midpoint hT,mul_one]
    field_simp [hσ]
  have he : gaussianVectorMean m (fun i ↦ brownianBlockMidpointPaths m σ T (r,x) i (T/2)) =
      (gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2+σ*x := by
    simp_rw [hVal]
    have hN : 0 < (m:ℝ)+1 := by positivity
    have hz : (∑ i, r.2 i) = 0 := (div_eq_zero_iff.mp hsum).resolve_right hN.ne'
    have hSplit (i : Fin (m+1)) : (p.1.1 i+p.1.2 i)/2+σ*(x+r.2 i) =
        p.1.1 i/2+p.1.2 i/2+(σ*x+σ*r.2 i) := by ring
    simp_rw [hSplit]
    unfold gaussianVectorMean
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.sum_div,← Finset.sum_div]
    simp_rw [← Finset.mul_sum]
    rw [hz,mul_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  exact he

/-- The actual compact soft redraw at any width is obtained by tilting the
independent common-midpoint reference and then restricting to the window. -/
theorem brownianSoftNearestLowerCompactKernel_apply_commonMidpoint (m : ℕ) (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : BrownianCompactOneLowerParameters m T) {S : Set (Fin (m+1) → C(Iic T,ℝ))} (mS : MeasurableSet S) :
    let μ := (brownianBlockMidpointResidualMeasure m σ T p).prod (gaussianReal 0 ((T/4)/((m:ℝ≥0)+1)))
    let W := brownianBlockCommonMidpointWeight m σ T H p
    let F := brownianBridgeWindowRestrict T ∘ brownianBlockMidpointPaths m σ T
    brownianSoftNearestLowerCompactKernel m σ hT H p S =
      (∫⁻ z, W z ∂μ)⁻¹ * (∫⁻ z in F ⁻¹' S, W z ∂μ) := by
  intro μ Z F
  let D := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  let R := brownianCompactOneLowerReference m σ hT p
  let P := brownianCompactOneLowerBandParameters m T p
  let W (q : BrownianBridgeFamily (m+1)) := brownianSoftBridgeTopBlockWeight T H (P.2.2.1,q)
  let U (q : Fin (m+1) → C(Iic T,ℝ)) := brownianSoftBridgeTopBlockWeight T H
    (P.2.2.1,brownianBridgeWindowExtend T q)
  have mD : Measurable D := measurable_brownianBridgeWindowRestrict T
  have mF : Measurable F := mD.comp (measurable_brownianBlockMidpointPaths _ _ _)
  have mU : Measurable U := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp
    (measurable_const.prodMk (measurable_brownianBridgeWindowExtend T))
  have hW (q : BrownianBridgeFamily (m+1)) : W q = U (D q) := by
    unfold W U brownianSoftBridgeTopBlockWeight brownianSoftBridgeChainWeight consecutiveGridProduct
    apply congrArg₂ (·*·)
    · apply Finset.prod_congr rfl
      intro i _
      exact brownianSoftBridgeInteraction_eq_of_paths_eqOn H
        (brownianBridgeWindowExtend_restrict_eqOn T q _) (brownianBridgeWindowExtend_restrict_eqOn T q _)
    · exact brownianSoftBridgeInteraction_eq_of_paths_eqOn H
        (brownianBridgeWindowExtend_restrict_eqOn T q _) (fun _ _ ↦ rfl)
  have hZ (z : BrownianBlockMidpointResidual m × ℝ) : Z z = U (F z) :=
    hW (brownianBlockMidpointPaths m σ T z)
  have hRef : R.map D = μ.map F := map_brownianCompactOneLowerReference_commonMidpoint m σ hT p
  have hDensity : (R.withDensity W).map D = (μ.withDensity Z).map F := by
    rw [map_withDensity_comp_eq mD hRef mU (fun f ↦ (hW f).symm),
      map_withDensity_comp_eq mF rfl mU (fun z ↦ (hZ z).symm)]
  have hInt : (∫⁻ f, W f ∂R) = ∫⁻ z, Z z ∂μ := by
    have h := congrArg (fun ν : Measure (Fin (m+1) → C(Iic T,ℝ)) ↦ ν univ) hDensity
    simpa only [Measure.map_apply mD MeasurableSet.univ,Measure.map_apply mF MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using h
  rw [brownianSoftNearestLowerCompactKernel_eq_bandTopProbability_map m σ hT H hH,
    brownianSoftBridgeBandTopProbability_toMeasure m σ hT H hH]
  change ((∫⁻ f, W f ∂brownianBridgeFamilyReferenceKernel σ hT P)⁻¹ •
    (brownianBridgeFamilyReferenceKernel σ hT P).withDensity W).map D S = _
  rw [← brownianCompactOneLowerReference_apply,Measure.map_smul _ mD.aemeasurable,hDensity,
    smul_apply,smul_eq_mul,hInt,Measure.map_apply mF mS,withDensity_apply _ (mF mS)]

end HalfSpaceKPZ
