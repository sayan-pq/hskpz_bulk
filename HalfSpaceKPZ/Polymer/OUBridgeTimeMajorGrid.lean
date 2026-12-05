module

public import HalfSpaceKPZ.Polymer.OUBridgeDeterminantGrid

/-! # The ordered OU window density in time-major coordinates -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {n k : ℕ}

/-- Each observation time records a complete ordered configuration. -/
@[expose] def timeMajorOUBridgeGridDensity (T : ℝ≥0) (τ : Fin k → ℝ≥0)
    (x y : Fin n → ℝ) (z : Fin k → Fin n → ℝ) : ℝ :=
  ouBridgeChamberGridDensity T τ x y (fun i j ↦ z j i)

private theorem map_withDensity_transpose {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X ≃ᵐ Y) (μ : Measure X) {f : X → ℝ≥0∞} (mf : Measurable f) :
    (μ.withDensity f).map E = (μ.map E).withDensity (f ∘ E.symm) := by
  apply Measure.ext_of_lintegral
  intro g mg
  have mGE : Measurable (fun z ↦ g (E z)) := mg.comp E.measurable
  rw [lintegral_map mg E.measurable,lintegral_withDensity_eq_lintegral_mul _ mf mGE,
    lintegral_withDensity_eq_lintegral_mul _ (mf.comp E.symm.measurable) mg,
    lintegral_map ((mf.comp E.symm.measurable).mul mg) E.measurable]
  simp only [Pi.mul_apply,Function.comp_apply,MeasurableEquiv.symm_apply_apply]

set_option maxHeartbeats 1100000 in
/-- Exact FDD of a conditioned OU window, with time as the leading index. -/
theorem map_ouBridgeFamily_interiorGrid_cond_survival_eq_ordered_timeMajor
    {T : ℝ≥0} (hT : 0 < T) (τ : Fin k → ℝ≥0) (hτ : StrictMono τ)
    (hBetween : ∀ i, τ i ∈ Ioo 0 T) (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ brownianPathLaw)
      (ouBridgeChamberSurvival T x y)).map
      (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun j i ↦ ornsteinUhlenbeckBridgePath T (x i) (y i) (p i) (τ j)) =
      volume.withDensity ({z : Fin k → Fin n → ℝ | ∀ j, StrictMono (z j)}.indicator
        (fun z ↦ ENNReal.ofReal (timeMajorOUBridgeGridDensity T τ x y z))) := by
  let E : (Fin n → Fin k → ℝ) ≃ᵐ (Fin k → Fin n → ℝ) :=
    { toFun := fun z j i ↦ z i j
      invFun := fun z i j ↦ z j i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_pi_apply i).comp (measurable_pi_apply j) }
  let P (p : Fin n → C(ℝ≥0,ℝ)) (i : Fin n) (j : Fin k) := ornsteinUhlenbeckBridgePath T (x i) (y i) (p i) (τ j)
  let W : (Fin n → Fin k → ℝ) → ℝ≥0∞ := (orderedPinGrid n k).indicator
    (fun z ↦ ENNReal.ofReal (ouBridgeChamberGridDensity T τ x y z))
  have mP : Measurable P := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_ornsteinUhlenbeckBridgePath _ _ _).comp (measurable_pi_apply _))
  have mS : MeasurableSet (orderedPinGrid n k) := by
    have hSet : orderedPinGrid n k = ⋂ j : Fin k, ⋂ a : {ij : Fin n × Fin n // ij.1 < ij.2},
        {z | z a.val.1 j < z a.val.2 j} := by
      ext z
      simp only [orderedPinGrid,mem_ofPred_eq,mem_iInter,Subtype.forall]
      exact forall_congr' fun j ↦ ⟨fun h a ha ↦ h ha,fun h i l hil ↦ h (i,l) hil⟩
    rw [hSet]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun a ↦ measurableSet_lt
      ((measurable_pi_apply j).comp (measurable_pi_apply a.val.1))
      ((measurable_pi_apply j).comp (measurable_pi_apply a.val.2))
  have mAug (a : Fin (k+2)) : Measurable
      (fun z : Fin n → Fin k → ℝ ↦ fun i ↦ augmentBridgeGrid (x i) (y i) (z i) a) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun a ↦ ?_) a
    · exact measurable_const
    · refine Fin.lastCases ?_ (fun j ↦ ?_) a
      · simpa only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last] using measurable_const (a := y i)
      · simp only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_castSucc]
        change Measurable ((fun v : Fin k → ℝ ↦ v j) ∘ (fun z : Fin n → Fin k → ℝ ↦ z i))
        exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  have mPred : Measurable (fun z ↦ ENNReal.ofReal (ouBridgeChamberGridDensity T τ x y z)) := by
    unfold ouBridgeChamberGridDensity ouOrderedTransitionDensity
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    apply Finset.measurable_prod
    intro j _
    exact ((measurable_noncollidingOUTransitionDensity n _).comp
      ((mAug j.castSucc).prodMk (mAug j.succ))).const_mul (n.factorial : ℝ)
  have mW : Measurable W := mPred.indicator mS
  have hVol : (volume : Measure (Fin n → Fin k → ℝ)).map E = volume := by
    change (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).map
      (fun z j i ↦ z i j) = Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
    exact map_finPi_transpose (fun (_ : Fin n) (_ : Fin k) ↦ (volume : Measure ℝ))
  change (ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ brownianPathLaw)
    (ouBridgeChamberSurvival T x y)).map (E ∘ P) = _
  rw [← Measure.map_map E.measurable mP,
    show (ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ brownianPathLaw)
      (ouBridgeChamberSurvival T x y)).map P = volume.withDensity W from
      map_ouBridgeFamily_interiorGrid_cond_survival_eq_ordered hT τ hτ hBetween x y hx hy,
    map_withDensity_transpose E volume mW,hVol]
  rfl

end HalfSpaceKPZ.Polymer
