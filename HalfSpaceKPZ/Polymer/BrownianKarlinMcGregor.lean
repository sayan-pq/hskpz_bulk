module

public import HalfSpaceKPZ.Polymer.BrownianChamberDisintegration
public import HalfSpaceKPZ.Polymer.BrownianOrderedBridgeAcceptanceContinuity
public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckOrderedBridgeDensity

/-! # Karlin–McGregor transition and pinned survival formulas -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {n : ℕ}

/-- The probability of no collisions for independent bridges equals the
heat determinant divided by the product of the pinned heat densities. -/
theorem brownianBridgeChamberSurvivalProbability_eq_det_div (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) {T : ℝ≥0} (hT : 0 < T) :
    brownianBridgeChamberSurvivalProbability T x y =
      brownianDeterminantTransition T x y/independentHeatDensity T x y := by
  have hC : ContinuousOn (brownianBridgeChamberSurvivalProbability T x) (brownianOrderedChamber n) := by
    intro z hz
    have h := continuousAt_brownianOrderedBridgeSurvivalProbability hT x z hx hz
    exact (h.comp (show ContinuousAt (fun w : Fin n → ℝ ↦ (x,w)) z from
      (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have h := bridgeProbability_mul_heatDensity_eq_determinant_of_continuousOn x hx hT hC y hy
  have hp : 0 < independentHeatDensity T x y :=
    Finset.prod_pos fun _ _ ↦ heatKernel_pos hT.ne' _
  exact (eq_div_iff hp.ne').2 ((mul_comm _ _).trans h)

private theorem brownianBridgeChamberSurvivalProbability_nonneg (T : ℝ≥0) (x y : Fin n → ℝ) :
    0 ≤ brownianBridgeChamberSurvivalProbability T x y :=
  ENNReal.toReal_nonneg

private theorem brownianBridgeChamberSurvivalProbability_le_one (T : ℝ≥0) (x y : Fin n → ℝ) :
    brownianBridgeChamberSurvivalProbability T x y ≤ 1 := measureReal_le_one

/-- The killed endpoint measure has the free density multiplied by the
conditional probability that the pinned bridges remain strictly ordered. -/
theorem map_brownianEndpoint_restrict_survival_eq_weighted {T : ℝ≥0} (hT : 0 < T) (x : Fin n → ℝ) :
    ((Measure.pi fun _ : Fin n ↦ brownianPathLaw).restrict (brownianChamberSurvival x T)).map
      (fun p : (Fin n → C(ℝ≥0,ℝ)) ↦ fun i ↦ x i+p i T) =
      volume.withDensity (fun z ↦ ENNReal.ofReal
        (independentHeatDensity T x z*brownianBridgeChamberSurvivalProbability T x z)) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let E (p : Fin n → C(ℝ≥0,ℝ)) := fun i ↦ x i+p i T
  let ρ := μ.map E
  let c := brownianBridgeChamberSurvivalProbability T x
  let d := independentHeatDensity T x
  let A := brownianChamberSurvival x T
  have hρ : ρ = volume.withDensity (fun z ↦ ENNReal.ofReal (d z)) :=
    map_brownianEndpoint_eq_withDensity hT x
  have mE : Measurable E := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add _
  have mC : Measurable c := measurable_brownianBridgeChamberSurvivalProbability hT x
  have mD : Measurable d := by unfold d independentHeatDensity heatKernel; fun_prop
  have hp : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have iC : Integrable c ρ := (integrable_const (1:ℝ)).mono' mC.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (brownianBridgeChamberSurvivalProbability_nonneg T x z)]
      exact brownianBridgeChamberSurvivalProbability_le_one T x z)
  ext S mS
  let g := S.indicator (fun _ : Fin n → ℝ ↦ (1:ℝ))
  have mG : Measurable g := measurable_const.indicator mS
  have hg (z : Fin n → ℝ) : |g z| ≤ 1 := by
    by_cases h : z ∈ S <;> simp [g,h]
  have he := integral_brownianChamberSurvival_eq_bridgeProbability x hT mG (by norm_num : (0:ℝ) ≤ 1) hg
  change (∫ p in A,g (E p) ∂μ) = ∫ z,c z*g z ∂volume.withDensity (fun z ↦ ENNReal.ofReal (d z)) at he
  rw [← hρ] at he
  have hLeft : (∫ p in A,g (E p) ∂μ) = (μ.restrict A).real (E ⁻¹' S) := by
    have hEq : (g ∘ E) = (E ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) := by
      funext p
      rfl
    change (∫ p,(g ∘ E) p ∂μ.restrict A) = _
    rw [hEq,integral_indicator_const _ (mE mS),smul_eq_mul,mul_one]
  have hRight : (∫ z,c z*g z ∂ρ) = ∫ z in S,c z ∂ρ := by
    rw [← integral_indicator mS]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by by_cases h : z ∈ S <;> simp [g,h]
  rw [hLeft,hRight] at he
  rw [Measure.map_apply mE mS,withDensity_apply _ mS]
  rw [← ofReal_measureReal (μ := μ.restrict A) (s := E ⁻¹' S),he,
    ofReal_integral_eq_lintegral_ofReal iC.integrableOn
      (Eventually.of_forall (brownianBridgeChamberSurvivalProbability_nonneg T x)),hρ,
    restrict_withDensity mS,lintegral_withDensity_eq_lintegral_mul _ mD.ennreal_ofReal mC.ennreal_ofReal]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)).symm

private theorem brownianBridgeChamberSurvivalProbability_eq_zero {T : ℝ≥0} (hT : 0 < T)
    (x y : Fin n → ℝ) (hy : y ∉ brownianOrderedChamber n) :
    brownianBridgeChamberSurvivalProbability T x y = 0 := by
  have hEmpty : brownianBridgeChamberSurvival T x y = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ hy ?_
    have hEnd (i : Fin n) : brownianBridgePath T (x i) (y i) (p i) T = y i :=
      bridge_at_duration hT.ne' (x i) (y i) (p i)
    change StrictMono y
    simpa only [hEnd] using (hp T le_rfl)
  simp [brownianBridgeChamberSurvivalProbability,hEmpty]

/-- The killed Brownian endpoint transition has exactly the determinant
as its Lebesgue density on the ordered chamber. -/
theorem map_brownianEndpoint_restrict_survival_eq_determinant {T : ℝ≥0} (hT : 0 < T)
    (x : Fin n → ℝ) (hx : StrictMono x) :
    ((Measure.pi fun _ : Fin n ↦ brownianPathLaw).restrict (brownianChamberSurvival x T)).map
      (fun p : (Fin n → C(ℝ≥0,ℝ)) ↦ fun i ↦ x i+p i T) =
      (volume.restrict (brownianOrderedChamber n)).withDensity
        (fun z ↦ ENNReal.ofReal (brownianDeterminantTransition T x z)) := by
  have hOpen : IsOpen (brownianOrderedChamber n) := by
    have he : brownianOrderedChamber n = ⋂ a : {ij : Fin n × Fin n // ij.1 < ij.2},
        {z : Fin n → ℝ | z a.val.1 < z a.val.2} := by
      ext z
      simp only [brownianOrderedChamber,mem_ofPred_eq,mem_iInter,Subtype.forall]
      exact ⟨fun h a ha ↦ h ha,fun h i j hij ↦ h (i,j) hij⟩
    rw [he]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply _) (continuous_apply _)
  rw [map_brownianEndpoint_restrict_survival_eq_weighted hT x]
  rw [← withDensity_indicator hOpen.measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ brownianOrderedChamber n
  · have hp : 0 < independentHeatDensity T x z := Finset.prod_pos (fun _ _ ↦ heatKernel_pos hT.ne' _)
    rw [indicator_of_mem hz,brownianBridgeChamberSurvivalProbability_eq_det_div x z hx hz hT,
      mul_comm (independentHeatDensity T x z),div_mul_cancel₀ _ hp.ne']
  · rw [indicator_of_notMem hz,brownianBridgeChamberSurvivalProbability_eq_zero hT x z hz,mul_zero,ENNReal.ofReal_zero]

end HalfSpaceKPZ.Polymer
