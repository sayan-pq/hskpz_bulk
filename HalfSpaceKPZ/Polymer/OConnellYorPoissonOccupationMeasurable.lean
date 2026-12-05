module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonOccupationSpatialLimit

/-! # Joint measurability of discrete and Gaussian bridge occupations -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem measurable_heatKernel_real_comp {X : Type*} [MeasurableSpace X] {s z : X → ℝ}
    (hs : Measurable s) (hz : Measurable z) : Measurable (fun w ↦ heatKernel (s w).toNNReal (z w)) :=
  measurable_heatKernel.comp ((measurable_real_toNNReal.comp hs).prodMk hz)

private theorem measurable_gaussianEntrance_comp {X : Type*} [MeasurableSpace X] {m : ℕ}
    {t : X → ℝ} {z : X → Fin m → ℝ} (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun w ↦ oyGaussianEntranceDensity (t w) (z w)) := by
  unfold oyGaussianEntranceDensity
  have hz' (i : Fin m) : Measurable (fun w ↦ z w i) := (measurable_pi_apply i).comp hz
  have hD : Measurable (fun w ↦ (Matrix.vandermonde (z w)).det) := by
    classical
    simp only [Matrix.det_apply',Matrix.vandermonde,Matrix.of_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul ?_
    exact Finset.measurable_prod _ fun i _ ↦ (hz' (σ i)).pow_const _
  exact ((Finset.measurable_prod _ fun i _ ↦ (ht.pow_const i.val).inv).mul hD).mul
    (Finset.measurable_prod _ fun j _ ↦ measurable_heatKernel_real_comp ht (hz' j))

private theorem measurable_gaussianTransition_comp {X : Type*} [MeasurableSpace X] {m : ℕ}
    {t : X → ℝ} {z z' : X → Fin m → ℝ} (ht : Measurable t) (hz : Measurable z) (hz' : Measurable z') :
    Measurable (fun w ↦ oyGaussianTransition (t w) (z w) (z' w)) := by
  unfold oyGaussianTransition
  have hD : Continuous (fun M : Fin m → Fin m → ℝ ↦ (Matrix.of M).det) :=
    Continuous.matrix_det continuous_id
  apply hD.measurable.comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact measurable_heatKernel_real_comp ht (((measurable_pi_apply j).comp hz').sub
    ((measurable_pi_apply i).comp hz))

private theorem measurableSet_strictMono_comp {X : Type*} [MeasurableSpace X] {m : ℕ}
    {z : X → Fin m → ℝ} (hz : Measurable z) :
    MeasurableSet {w | StrictMono (z w)} := by
  have he : {w | StrictMono (z w)} = ⋂ (i : Fin m) (j : Fin m), {w | i < j → z w i < z w j} := by
    ext w
    simp only [StrictMono,mem_ofPred_eq,mem_iInter]
  rw [he]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i < j
  · simpa only [h,true_implies,Function.comp_apply] using
      measurableSet_lt ((measurable_pi_apply i).comp hz) ((measurable_pi_apply j).comp hz)
  · simp [h]

theorem measurable_oyGaussianCylinderDensity_comp {X : Type*} [MeasurableSpace X] {m r : ℕ}
    {u : X → Fin (r+1) → ℝ} {t x : ℝ} {z : X → Fin (r+1) → Fin m → ℝ}
    (hu : Measurable u) (hz : Measurable z) :
    Measurable (fun w ↦ oyGaussianCylinderDensity (u w) t x (z w)) := by
  classical
  have hu' (j : Fin (r+1)) : Measurable (fun w ↦ u w j) := (measurable_pi_apply j).comp hu
  have hz' (j : Fin (r+1)) : Measurable (fun w ↦ z w j) := (measurable_pi_apply j).comp hz
  have hOrd : MeasurableSet {w | ∀ j, StrictMono (z w j)} := by
    rw [show {w | ∀ j, StrictMono (z w j)} = ⋂ j, {w | StrictMono (z w j)} by ext w; simp]
    exact MeasurableSet.iInter (fun j ↦ measurableSet_strictMono_comp (hz' j))
  unfold oyGaussianCylinderDensity
  refine Measurable.ite hOrd (Measurable.div_const ?_ _) measurable_const
  apply Measurable.mul
  · exact (measurable_gaussianEntrance_comp (hu' 0) (hz' 0)).mul
      (Finset.measurable_prod _ fun j _ ↦ measurable_gaussianTransition_comp
        ((hu' j.succ).sub (hu' j.castSucc)) (hz' j.castSucc) (hz' j.succ))
  · apply measurable_gaussianEntrance_comp (measurable_const.sub (hu' (Fin.last r)))
    exact Measurable.of_eval (fun i ↦ measurable_const.sub
      ((measurable_pi_apply i.rev).comp (hz' (Fin.last r))))

/-- Jointly measurable in arbitrary measurable time and space queries. -/
theorem measurable_oyGaussianBridgeStripOccupation_comp {X : Type*} [MeasurableSpace X]
    {m r : ℕ} {t x : ℝ} {u z : X → Fin (r+1) → ℝ} (hu : Measurable u) (hz : Measurable z) :
    Measurable (fun w ↦ oyGaussianBridgeStripOccupation m (u w) t x (z w)) := by
  unfold oyGaussianBridgeStripOccupation
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  apply (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Fin (r+1) → Fin m → ℝ)))
    (?_ : StronglyMeasurable (fun p : X × (Fin (r+1) → Fin m → ℝ) ↦
      oyGaussianCylinderDensity (u p.1) t x (oyInsertCutCoordinates i (fun j ↦ -z p.1 j) p.2)))).measurable
  apply Measurable.stronglyMeasurable
  apply measurable_oyGaussianCylinderDensity_comp (hu.comp measurable_fst)
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro a
  refine Fin.succAboveCases (i := i j) ?_ (fun l ↦ ?_) a
  · simp only [oyInsertCutCoordinates,Fin.insertNth_apply_same]
    exact (((measurable_pi_apply j).comp hz).comp measurable_fst).neg
  · simp only [oyInsertCutCoordinates,Fin.insertNth_apply_succAbove]
    exact (measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_snd)

private theorem continuous_oyPoissonAtom_rate (j : ℤ) : Continuous (fun rate ↦ oyPoissonAtom rate j) := by
  classical
  by_cases hj : 0 ≤ j
  · simp only [oyPoissonAtom,ite_eq_left hj,ProbabilityTheory.poissonMeasure_real_singleton]
    fun_prop
  · simp only [oyPoissonAtom,ite_eq_right hj,continuous_const]

private theorem continuous_oyPoissonNonintersectingTransition_gap {m : ℕ} (rate : ℝ≥0)
    (a b : OYParticleConfiguration m) : Continuous (fun d ↦ oyPoissonNonintersectingTransition rate d a b) := by
  unfold oyPoissonNonintersectingTransition
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_oyPoissonAtom_rate ((b.level j:ℤ)-(a.level i:ℤ))).comp (by fun_prop)

theorem measurable_oyPoissonBridgeStripOccupation_comp {X : Type*} [MeasurableSpace X]
    {m r L : ℕ} {t : ℝ} (rate : ℝ≥0) (a b : ↥(oyBoundedConfigurations m L)) (ℓ : ℕ)
    {u v : X → Fin (r+1) → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun w ↦ oyPoissonBridgeStripOccupation rate t (u w) a b ℓ (v w)) := by
  unfold oyPoissonBridgeStripOccupation
  refine Finset.measurable_sum _ fun c _ ↦ Measurable.mul ?_ ?_
  · have he (j : Fin (r+1)) : Measurable (fun w ↦ u w j) := (measurable_pi_apply j).comp hu
    unfold oyPoissonNonintersectingBridgeCylinderMass
    refine Measurable.div_const (Measurable.mul (Measurable.mul ?_ ?_) ?_) _
    · exact (continuous_oyPoissonNonintersectingTransition_gap rate a.val (c 0).val).measurable.comp (he 0)
    · exact Finset.measurable_prod _ fun j _ ↦
        (continuous_oyPoissonNonintersectingTransition_gap rate (c j.castSucc).val (c j.succ).val).measurable.comp
          ((he j.succ).sub (he j.castSucc))
    · exact (continuous_oyPoissonNonintersectingTransition_gap rate (c (Fin.last r)).val b.val).measurable.comp
        (measurable_const.sub (he (Fin.last r)))
  · apply Finset.measurable_prod
    intro j _
    unfold oyConfigurationStripOccupation
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_Ico.preimage ((measurable_pi_apply j).comp hv)

end HalfSpaceKPZ.Polymer
