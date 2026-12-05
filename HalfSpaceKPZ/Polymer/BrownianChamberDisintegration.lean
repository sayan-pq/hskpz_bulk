module

public import HalfSpaceKPZ.Polymer.BrownianKilledDeterminant
public import HalfSpaceKPZ.Probability.BridgeBarrier
import Mathlib.MeasureTheory.Integral.Prod

/-! # Disintegrating an ordered Brownian path family over its endpoint vector -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The centered Brownian bridge extended constantly after its terminal time. -/
@[expose] def continuousCenteredBrownianBridge (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) where
  toFun t := p (min t T)-((min t T : ℝ≥0):ℝ)/(T:ℝ)*p T
  continuous_toFun := (p.continuous.comp (continuous_id.min continuous_const)).sub
    (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).mul_const _)

theorem measurable_continuousCenteredBrownianBridge (T : ℝ≥0) :
    Measurable (continuousCenteredBrownianBridge T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ (ContinuousMap.measurable_eval (min t T)).sub
    ((ContinuousMap.measurable_eval T).const_mul _)

private theorem continuousCenteredBrownianBridge_comap (T : ℝ≥0) :
    MeasurableSpace.comap (continuousCenteredBrownianBridge T) (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) =
    MeasurableSpace.comap (brownianCenteredBridge T) inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  change MeasurableSpace.comap (continuousCenteredBrownianBridge T) (⨆ t : ℝ≥0,
    MeasurableSpace.comap (fun p : C(ℝ≥0,ℝ) ↦ p t) inferInstance) =
      MeasurableSpace.comap (brownianCenteredBridge T) (⨆ t : Iic T,
        MeasurableSpace.comap (fun p : Iic T → ℝ ↦ p t) inferInstance)
  simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
  apply le_antisymm
  · apply iSup_le
    intro t
    refine le_iSup_of_le (⟨min t T,min_le_right _ _⟩ : Iic T) ?_
    rfl
  · apply iSup_le
    intro t
    refine le_iSup_of_le t.val ?_
    have he : (fun p : C(ℝ≥0,ℝ) ↦ brownianCenteredBridge T p t) =
        fun p ↦ continuousCenteredBrownianBridge T p t.val := by
      funext p
      simp only [continuousCenteredBrownianBridge,brownianCenteredBridge,ContinuousMap.coe_mk,
        centeredBridge,min_eq_left (show t.val ≤ T from t.property)]
    change MeasurableSpace.comap (fun p : C(ℝ≥0,ℝ) ↦ brownianCenteredBridge T p t) _ ≤
      MeasurableSpace.comap (fun p : C(ℝ≥0,ℝ) ↦ continuousCenteredBrownianBridge T p t.val) _
    rw [he]

/-- The full stopped centered bridge path is independent of the Brownian endpoint. -/
theorem indepFun_continuousCenteredBrownianBridge_endpoint {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (fun p : C(ℝ≥0,ℝ) ↦ p T) (continuousCenteredBrownianBridge T) brownianPathLaw := by
  have h := (indepFun_centeredBridge_endpoint isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal hT.ne').symm
  change IndepFun (fun p : C(ℝ≥0,ℝ) ↦ p T) (brownianCenteredBridge T) brownianPathLaw at h
  unfold IndepFun ProbabilityTheory.Kernel.IndepFun at h ⊢
  rw [continuousCenteredBrownianBridge_comap]
  exact h

private abbrev BrownianPaths (n : ℕ) := Fin n → C(ℝ≥0,ℝ)

private def endpoint (T : ℝ≥0) (x : Fin n → ℝ) (p : BrownianPaths n) : Fin n → ℝ :=
  fun i ↦ x i+p i T

private theorem measurable_endpoint (T : ℝ≥0) (x : Fin n → ℝ) : Measurable (endpoint T x) :=
  Measurable.of_eval fun i ↦ ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add _

private def centerPaths (T : ℝ≥0) (p : BrownianPaths n) : BrownianPaths n :=
  fun i ↦ continuousCenteredBrownianBridge T (p i)

private theorem measurable_centerPaths (T : ℝ≥0) : Measurable (centerPaths (n := n) T) :=
  Measurable.of_eval fun i ↦ (measurable_continuousCenteredBrownianBridge T).comp (measurable_pi_apply i)

/-- Independent Brownian bridge noises are independent of the entire endpoint vector. -/
theorem map_brownianFamily_endpoint_centered {T : ℝ≥0} (hT : 0 < T) (x : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ brownianPathLaw).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦
        ((fun i ↦ x i+p i T),(fun i ↦ continuousCenteredBrownianBridge T (p i)))) =
      (volume.withDensity (fun y ↦ ENNReal.ofReal (independentHeatDensity T x y))).prod
        ((Measure.pi fun _ : Fin n ↦ brownianPathLaw).map
          (fun p i ↦ continuousCenteredBrownianBridge T (p i))) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let B := continuousCenteredBrownianBridge T
  let E (i : Fin n) (p : C(ℝ≥0,ℝ)) := x i+p T
  have mB : Measurable B := measurable_continuousCenteredBrownianBridge T
  have mE (i : Fin n) : Measurable (E i) := (ContinuousMap.measurable_eval T).const_add _
  have h (i : Fin n) : brownianPathLaw.map (fun p ↦ (E i p,B p)) =
      (brownianPathLaw.map (E i)).prod (brownianPathLaw.map B) := by
    have h' := (indepFun_continuousCenteredBrownianBridge_endpoint hT).comp
      (φ := fun y : ℝ ↦ x i+y) (ψ := id) (by fun_prop) measurable_id
    exact h'.map_prod_eq_prod_map_map (mE i).aemeasurable mB.aemeasurable
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ C(ℝ≥0,ℝ) (Fin n)
  have hf : Measurable (fun p : BrownianPaths n ↦ fun i ↦ (E i (p i),B (p i))) :=
    Measurable.of_eval fun i ↦ ((mE i).prodMk mB).comp (measurable_pi_apply i)
  have hi (i : Fin n) : IsProbabilityMeasure (brownianPathLaw.map (fun p ↦ (E i p,B p))) :=
    (brownianPathLaw.isProbabilityMeasure_map_iff ((mE i).prodMk mB).aemeasurable).2 inferInstance
  have hE (i : Fin n) : IsProbabilityMeasure (brownianPathLaw.map (E i)) :=
    (brownianPathLaw.isProbabilityMeasure_map_iff (mE i).aemeasurable).2 inferInstance
  have hB : IsProbabilityMeasure (brownianPathLaw.map B) :=
    (brownianPathLaw.isProbabilityMeasure_map_iff mB.aemeasurable).2 inferInstance
  have he := measurePreserving_arrowProdEquivProdArrow ℝ C(ℝ≥0,ℝ) (Fin n)
    (fun i ↦ brownianPathLaw.map (E i)) (fun _ ↦ brownianPathLaw.map B)
  have hEP : μ.map (endpoint T x) = Measure.pi (fun i ↦ brownianPathLaw.map (E i)) :=
    Measure.pi_map_pi fun i ↦ (mE i).aemeasurable
  have hBP : μ.map (centerPaths T) = Measure.pi (fun _ : Fin n ↦ brownianPathLaw.map B) :=
    Measure.pi_map_pi fun _ ↦ mB.aemeasurable
  have heD : μ.map (endpoint T x) = volume.withDensity
      (fun y ↦ ENNReal.ofReal (independentHeatDensity T x y)) := map_brownianEndpoint_eq_withDensity hT x
  change μ.map (e ∘ fun p i ↦ (E i (p i),B (p i))) = _
  rw [← Measure.map_map e.measurable hf,Measure.pi_map_pi (fun i ↦ ((mE i).prodMk mB).aemeasurable)]
  simp_rw [h]
  exact he.map_eq.trans (by rw [← hEP,← hBP,heD]; rfl)


/-- Simultaneous strict order of an independent family of pinned Brownian paths. -/
@[expose] def brownianBridgeChamberSurvival (T : ℝ≥0) (x y : Fin n → ℝ) : Set (Fin n → C(ℝ≥0,ℝ)) :=
  {p | ∀ t ≤ T, StrictMono (fun i ↦ brownianBridgePath T (x i) (y i) (p i) t)}

/-- Conditional survival probability when both endpoint vectors are fixed. -/
@[expose] def brownianBridgeChamberSurvivalProbability (T : ℝ≥0) (x y : Fin n → ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ brownianPathLaw).real (brownianBridgeChamberSurvival T x y)

private def endpointShift (T : ℝ≥0) (x : Fin n → ℝ) (w : (Fin n → ℝ) × BrownianPaths n)
    (i : Fin n) : C(ℝ≥0,ℝ) where
  toFun t := w.2 i t+(t:ℝ)/(T:ℝ)*(w.1 i-x i)
  continuous_toFun := (w.2 i).continuous.add ((NNReal.continuous_coe.div_const _).mul_const _)

private theorem measurable_endpointShift (T : ℝ≥0) (x : Fin n → ℝ) :
    Measurable (endpointShift T x) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval t).comp ((measurable_pi_apply i).comp measurable_snd)).add
    ((((measurable_pi_apply i).comp measurable_fst).sub_const _).const_mul _)

private def shiftedSurvival (T : ℝ≥0) (x : Fin n → ℝ) : Set ((Fin n → ℝ) × BrownianPaths n) :=
  endpointShift T x ⁻¹' brownianChamberSurvival x T

private theorem measurableSet_shiftedSurvival {T : ℝ≥0} (hT : 0 < T) (x : Fin n → ℝ) :
    MeasurableSet (shiftedSurvival T x) := (measurableSet_brownianChamberSurvival x hT).preimage
      (measurable_endpointShift T x)

private theorem mem_shiftedSurvival_centerPaths (T : ℝ≥0) (x y : Fin n → ℝ) (p : BrownianPaths n) :
    (y,centerPaths T p) ∈ shiftedSurvival T x ↔ p ∈ brownianBridgeChamberSurvival T x y := by
  have he (i : Fin n) (t : ℝ≥0) (ht : t ≤ T) :
      x i+endpointShift T x (y,centerPaths T p) i t = brownianBridgePath T (x i) (y i) (p i) t := by
    simp only [endpointShift,centerPaths,continuousCenteredBrownianBridge,brownianBridgePath,
      ContinuousMap.coe_mk,bridge,centeredBridge,min_eq_left ht]
    ring
  change (∀ t ≤ T, StrictMono (fun i ↦ x i+endpointShift T x (y,centerPaths T p) i t)) ↔ _
  simp only [brownianBridgeChamberSurvival,mem_ofPred_eq]
  exact forall_congr' fun t ↦ imp_congr_right fun ht ↦ by simp only [he _ _ ht]

private theorem mem_shiftedSurvival_endpoint_centerPaths {T : ℝ≥0} (x : Fin n → ℝ)
    (p : BrownianPaths n) : (endpoint T x p,centerPaths T p) ∈ shiftedSurvival T x ↔
      p ∈ brownianChamberSurvival x T := by
  rw [mem_shiftedSurvival_centerPaths]
  have he (i : Fin n) (t : ℝ≥0) :
      brownianBridgePath T (x i) (endpoint T x p i) (p i) t = x i+p i t := by
    simp only [endpoint,brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge,add_sub_cancel_left]
    ring
  simp only [brownianBridgeChamberSurvival,brownianChamberSurvival,mem_ofPred_eq,he]

theorem measurableSet_brownianBridgeChamberSurvival {T : ℝ≥0} (hT : 0 < T) (x y : Fin n → ℝ) :
    MeasurableSet (brownianBridgeChamberSurvival T x y) := by
  suffices he : brownianBridgeChamberSurvival T x y =
      (fun p ↦ (y,centerPaths T p)) ⁻¹' shiftedSurvival T x by
    rw [he]
    exact (measurableSet_shiftedSurvival hT x).preimage (measurable_const.prodMk (measurable_centerPaths T))
  exact Set.ext fun p ↦ (mem_shiftedSurvival_centerPaths T x y p).symm

private theorem measure_shiftedSurvival_fiber (T : ℝ≥0) (x y : Fin n → ℝ) (hT : 0 < T) :
    ((Measure.pi fun _ : Fin n ↦ brownianPathLaw).map (centerPaths T)) ((Prod.mk y) ⁻¹' shiftedSurvival T x) =
      (Measure.pi fun _ : Fin n ↦ brownianPathLaw) (brownianBridgeChamberSurvival T x y) := by
  rw [Measure.map_apply (measurable_centerPaths T) (measurable_prodMk_left (measurableSet_shiftedSurvival hT x))]
  congr 1
  exact Set.ext fun p ↦ mem_shiftedSurvival_centerPaths T x y p

theorem measurable_brownianBridgeChamberSurvivalProbability {T : ℝ≥0} (hT : 0 < T) (x : Fin n → ℝ) :
    Measurable (brownianBridgeChamberSurvivalProbability T x) := by
  let ν := (Measure.pi fun _ : Fin n ↦ brownianPathLaw).map (centerPaths T)
  have hm : Measurable (fun y ↦ ν ((Prod.mk y) ⁻¹' shiftedSurvival T x)) :=
    measurable_measure_prodMk_left (measurableSet_shiftedSurvival hT x)
  convert hm.ennreal_toReal using 1
  funext y
  exact congrArg ENNReal.toReal (measure_shiftedSurvival_fiber T x y hT).symm

/-- Disintegrating at the terminal vector expresses the killed endpoint law
as the free endpoint law weighted by the pinned bridge survival probability. -/
theorem integral_brownianChamberSurvival_eq_bridgeProbability (x : Fin n → ℝ) {T : ℝ≥0} (hT : 0 < T)
    {g : (Fin n → ℝ) → ℝ} (mg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ z, |g z| ≤ B) :
    (∫ p in brownianChamberSurvival x T, g (fun i ↦ x i+p i T)
      ∂(Measure.pi fun _ : Fin n ↦ brownianPathLaw)) =
      ∫ z, brownianBridgeChamberSurvivalProbability T x z*g z
        ∂volume.withDensity (fun z ↦ ENNReal.ofReal (independentHeatDensity T x z)) := by
  let μ := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let ν := μ.map (centerPaths T)
  let ρ := volume.withDensity (fun z ↦ ENNReal.ofReal (independentHeatDensity T x z))
  let S := shiftedSurvival T x
  let H : (Fin n → ℝ) × BrownianPaths n → ℝ := S.indicator (g ∘ Prod.fst)
  let E (p : BrownianPaths n) := (endpoint T x p, centerPaths T p)
  have mS : MeasurableSet S := measurableSet_shiftedSurvival hT x
  have mH : Measurable H := (mg.comp measurable_fst).indicator mS
  have mE : Measurable E := (measurable_endpoint T x).prodMk (measurable_centerPaths T)
  have hmap : μ.map E = ρ.prod ν := map_brownianFamily_endpoint_centered hT x
  have hρ : IsProbabilityMeasure ρ := by
    unfold ρ
    rw [← map_brownianEndpoint_eq_withDensity hT x]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_endpoint T x).aemeasurable).2 inferInstance
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_centerPaths T).aemeasurable).2 inferInstance
  have iH : Integrable H (ρ.prod ν) := (integrable_const B).mono' mH.aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs]
      by_cases hw : w ∈ S
      · change |S.indicator (g ∘ Prod.fst) w| ≤ B
        rw [indicator_of_mem hw]
        exact hg _
      · change |S.indicator (g ∘ Prod.fst) w| ≤ B
        rw [indicator_of_notMem hw,abs_zero]
        exact hB)
  have he : (brownianChamberSurvival x T).indicator (g ∘ endpoint T x) = H ∘ E := by
    funext p
    have hmem : E p ∈ S ↔ p ∈ brownianChamberSurvival x T :=
      mem_shiftedSurvival_endpoint_centerPaths x p
    by_cases hp : p ∈ brownianChamberSurvival x T
    · simp only [H,Function.comp_apply,indicator_of_mem hp,indicator_of_mem (hmem.mpr hp)]
      rfl
    · simp only [H,Function.comp_apply,indicator_of_notMem hp,
        indicator_of_notMem (fun h ↦ hp (hmem.mp h))]
  rw [← integral_indicator (measurableSet_brownianChamberSurvival x hT)]
  change (∫ p,(brownianChamberSurvival x T).indicator (g ∘ endpoint T x) p ∂μ) = _
  rw [he]
  change (∫ p,H (E p) ∂μ) = ∫ z,brownianBridgeChamberSurvivalProbability T x z*g z ∂ρ
  rw [← integral_map mE.aemeasurable mH.aestronglyMeasurable,hmap,integral_prod H iH]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  have hf : (fun p ↦ H (z,p)) = ((Prod.mk z) ⁻¹' S).indicator (fun _ ↦ g z) := by
    funext p
    rfl
  change (∫ p,H (z,p) ∂ν) = _
  rw [hf,integral_indicator_const _ (measurable_prodMk_left mS),smul_eq_mul]
  unfold Measure.real
  change (((Measure.pi fun _ : Fin n ↦ brownianPathLaw).map (centerPaths T))
    ((Prod.mk z) ⁻¹' shiftedSurvival T x)).toReal*g z = _
  rw [measure_shiftedSurvival_fiber T x z hT]
  rfl


/-- The pinned survival probability, times the free endpoint density,
represents the determinant against all bounded Lipschitz chamber tests. -/
theorem integral_bridgeProbability_mul_heatDensity_eq_determinant (x : Fin n → ℝ)
    (hx : StrictMono x) {T : ℝ≥0} (hT : 0 < T)
    {g : (Fin n → ℝ) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L g) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z, |g z| ≤ B) (hzero : ∀ z ∉ brownianOrderedChamber n,g z = 0) :
    (∫ z, (independentHeatDensity T x z*brownianBridgeChamberSurvivalProbability T x z)*g z) =
      ∫ z,brownianDeterminantTransition T x z*g z := by
  have he := (integral_brownianChamberSurvival_eq_bridgeProbability x hT hL.continuous.measurable hB hg).symm.trans
    (integral_brownianChamberSurvival_eq_determinant x hx hT hL hB hg hzero)
  have mD : Measurable (fun z ↦ (independentHeatDensity T x z).toNNReal) := by
    unfold independentHeatDensity heatKernel
    fun_prop
  have hD (z : Fin n → ℝ) : 0 ≤ independentHeatDensity T x z :=
    Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
  change (∫ z,brownianBridgeChamberSurvivalProbability T x z*g z
      ∂volume.withDensity (fun z ↦ ((independentHeatDensity T x z).toNNReal : ℝ≥0∞))) = _ at he
  rw [integral_withDensity_eq_integral_smul mD] at he
  simpa only [NNReal.smul_def,Real.coe_toNNReal _ (hD _),smul_eq_mul,mul_assoc] using he


private theorem isOpen_brownianOrderedChamber (n : ℕ) : IsOpen (brownianOrderedChamber n) := by
  have he : brownianOrderedChamber n = ⋂ a : {ij : Fin n × Fin n // ij.1 < ij.2},
      {z : Fin n → ℝ | z a.val.1 < z a.val.2} := by
    ext z
    simp only [brownianOrderedChamber,mem_ofPred_eq,mem_iInter,Subtype.forall]
    exact ⟨fun h a ha ↦ h ha,fun h i j hij ↦ h (i,j) hij⟩
  rw [he]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply _) (continuous_apply _)

private theorem continuous_brownianDeterminantTransition (T : ℝ≥0) (x : Fin n → ℝ) :
    Continuous (brownianDeterminantTransition T x) := by
  unfold brownianDeterminantTransition
  simp_rw [heatKernel_apply]
  fun_prop

private theorem continuous_independentHeatDensity (T : ℝ≥0) (x : Fin n → ℝ) :
    Continuous (independentHeatDensity T x) := by
  unfold independentHeatDensity
  simp_rw [heatKernel_apply]
  fun_prop

private theorem le_of_chamber_test_integrals {f h : (Fin n → ℝ) → ℝ}
    (cf : ContinuousOn f (brownianOrderedChamber n)) (ch : ContinuousOn h (brownianOrderedChamber n))
    (hTest : ∀ (g : (Fin n → ℝ) → ℝ), LipschitzWith 1 g → ∀ B : ℝ, 0 ≤ B →
      (∀ z, |g z| ≤ B) → (∀ z ∉ brownianOrderedChamber n,g z = 0) →
      (∫ z,f z*g z) ≤ ∫ z,h z*g z) {z : Fin n → ℝ} (hz : z ∈ brownianOrderedChamber n) : f z ≤ h z := by
  by_contra! hbad
  have hN : ∀ᶠ w in nhds z, w ∈ brownianOrderedChamber n :=
    (isOpen_brownianOrderedChamber n).mem_nhds hz
  have hC := ((ch z hz).continuousAt hN).eventually_lt ((cf z hz).continuousAt hN) hbad
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hN.and hC)
  let r := ε/2
  have hr : 0 < r := by positivity
  have hRobust (w : Fin n → ℝ) (hw : w ∈ Metric.closedBall z r) :
      w ∈ brownianOrderedChamber n ∧ h w < f w :=
    hBall (Metric.closedBall_subset_ball (by dsimp [r]; linarith : r < ε) hw)
  let g (w : Fin n → ℝ) := max 0 (r-dist w z)
  have gL0 : LipschitzWith 1 (fun w ↦ r-dist w z) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm,NNReal.coe_one,one_mul] using
      (LipschitzWith.dist_left z).dist_le_mul a b
  have gL : LipschitzWith 1 g := gL0.const_max 0
  have gB (w : Fin n → ℝ) : |g w| ≤ r := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hr.le (sub_le_self _ dist_nonneg)
  have gZero (w : Fin n → ℝ) (hw : w ∉ Metric.closedBall z r) : g w = 0 :=
    max_eq_left (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hw)))
  have hZero (w : Fin n → ℝ) (hw : w ∉ brownianOrderedChamber n) : g w = 0 :=
    gZero w (fun hw' ↦ hw (hRobust _ hw').1)
  have hSupp : HasCompactSupport g :=
    (isCompact_closedBall z r).of_isClosed_subset isClosed_closure
      (closure_minimal (fun w hw ↦ not_not.mp fun he ↦ hw (gZero w he)) Metric.isClosed_closedBall)
  have hCMul (k : (Fin n → ℝ) → ℝ) (ck : ContinuousOn k (brownianOrderedChamber n)) :
      Continuous (fun w ↦ k w*g w) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    by_cases hw : w ∈ Metric.closedBall z r
    · exact ((ck w (hRobust w hw).1).continuousAt ((isOpen_brownianOrderedChamber n).mem_nhds
        (hRobust w hw).1)).mul gL.continuous.continuousAt
    · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      have hNw : ∀ᶠ v in nhds w, v ∉ Metric.closedBall z r :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw
      exact hNw.mono fun v hv ↦ by
        change k v*g v = 0
        rw [gZero v hv,mul_zero]
  have hfInt := (hCMul f cf).integrable_of_hasCompactSupport (μ := volume) hSupp.mul_left
  have hhInt := (hCMul h ch).integrable_of_hasCompactSupport (μ := volume) hSupp.mul_left
  have hnonneg (w : Fin n → ℝ) : 0 ≤ f w*g w-h w*g w := by
    by_cases hw : w ∈ Metric.closedBall z r
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hRobust w hw).2.le (le_max_left _ _))
    · simp [gZero w hw]
  have hne : f z*g z-h z*g z ≠ 0 := by
    have hgz : g z = r := by simp [g,hr.le]
    rw [hgz,← sub_mul]
    exact (mul_pos (sub_pos.mpr hbad) hr).ne'
  have hpos := integral_pos_of_integrable_nonneg_ne_zero
    ((hCMul f cf).sub (hCMul h ch)) (hfInt.sub hhInt) hnonneg hne
  change 0 < ∫ x,f x*g x - h x*g x at hpos
  rw [integral_sub hfInt hhInt] at hpos
  exact (not_lt_of_ge (hTest g gL r hr.le gB hZero)) (sub_pos.mp hpos)

/-- If the pinned avoidance probability is continuous on the strict chamber,
the heat determinant formula holds at every ordered terminal vector by
localization of the verified test identity. -/
theorem bridgeProbability_mul_heatDensity_eq_determinant_of_continuousOn (x : Fin n → ℝ)
    (hx : StrictMono x) {T : ℝ≥0} (hT : 0 < T)
    (hC : ContinuousOn (brownianBridgeChamberSurvivalProbability T x) (brownianOrderedChamber n))
    (y : Fin n → ℝ) (hy : StrictMono y) :
    independentHeatDensity T x y*brownianBridgeChamberSurvivalProbability T x y =
      brownianDeterminantTransition T x y := by
  have hP := (continuous_independentHeatDensity T x).continuousOn.mul hC
  have hD : ContinuousOn (brownianDeterminantTransition T x) (brownianOrderedChamber n) :=
    (continuous_brownianDeterminantTransition T x).continuousOn
  have hTest (g : (Fin n → ℝ) → ℝ) (hL : LipschitzWith 1 g) (B : ℝ) (hB : 0 ≤ B)
      (hg : ∀ z, |g z| ≤ B) (hzero : ∀ z ∉ brownianOrderedChamber n,g z = 0) :=
    integral_bridgeProbability_mul_heatDensity_eq_determinant x hx hT hL hB hg hzero
  exact le_antisymm (le_of_chamber_test_integrals hP hD
    (fun g hL B hB hg hzero ↦ (hTest g hL B hB hg hzero).le) hy)
    (le_of_chamber_test_integrals hD hP (fun g hL B hB hg hzero ↦ (hTest g hL B hB hg hzero).ge) hy)

end HalfSpaceKPZ.Polymer
