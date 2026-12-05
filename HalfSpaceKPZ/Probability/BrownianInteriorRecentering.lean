module

public import HalfSpaceKPZ.Probability.BrownianStationaryIncrements
public import HalfSpaceKPZ.Probability.TwoSidedBrownian

/-! # Recenter a one-sided Brownian path at an interior point -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- A one-sided path stopped at a deterministic time. -/
@[expose] def stoppedBrownianPath (u : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) where
  toFun x := p (min u x)
  continuous_toFun := p.continuous.comp (continuous_const.min continuous_id)

theorem measurable_stoppedBrownianPath (u : ℝ≥0) : Measurable (stoppedBrownianPath u) :=
  ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval (min u x)

/-- The negative-direction increments around an interior point, stopped
when the original one-sided path reaches its initial time. -/
@[expose] def backwardRecenteringPath (u : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) where
  toFun x := p (u-min u x)-p u
  continuous_toFun :=
    (p.continuous.comp (continuous_const.sub (continuous_const.min continuous_id))).sub continuous_const

theorem measurable_backwardRecenteringPath (u : ℝ≥0) : Measurable (backwardRecenteringPath u) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval (u-min u x)).sub (ContinuousMap.measurable_eval u)

private theorem continuousMap_comap_fun :
    (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap
      ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) = (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
  change MeasurableSpace.comap ((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) MeasurableSpace.pi =
    ContinuousMap.measurableSpace
  rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup,ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.comap_comp,Function.comp_def]

private theorem indepFun_shifted_backward (u : ℝ≥0) :
    IndepFun (shiftedBrownianPath u) (backwardRecenteringPath u) brownianPathLaw := by
  let B := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  let L (x : ℝ≥0) : Iic u := ⟨u-min u x, (show u-min u x ≤ u from tsub_le_self)⟩
  let U : Iic u := ⟨u,le_rfl⟩
  let T (p : Iic u → ℝ) (x : ℝ≥0) := p (L x)-p U
  have mT : Measurable T := Measurable.of_eval fun x =>
    (measurable_pi_apply (L x)).sub (measurable_pi_apply U)
  have h := (B.indepFun_shift u).comp measurable_id mT
  change IndepFun (((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) ∘ shiftedBrownianPath u)
    (((⇑) : C(ℝ≥0,ℝ) → (ℝ≥0 → ℝ)) ∘ backwardRecenteringPath u) brownianPathLaw at h
  unfold IndepFun Kernel.IndepFun at h ⊢
  rwa [← MeasurableSpace.comap_comp,← MeasurableSpace.comap_comp,continuousMap_comap_fun] at h

/-- The two halves seen from an interior point have the law of independent
Brownian paths with the backward branch stopped at the original boundary. -/
theorem map_BrownianPath_interior_branches (u : ℝ≥0) :
    brownianPathLaw.map (fun p => (shiftedBrownianPath u p,backwardRecenteringPath u p)) =
      brownianPathPairLaw.map (Prod.map id (stoppedBrownianPath u)) := by
  have hEq : backwardRecenteringPath u = stoppedBrownianPath u ∘ reversedBrownianPath u := by
    funext p
    ext x
    change p (u-min u x)-p u = p (u-min u x)-p (max u (min u x))
    rw [max_eq_left (min_le_left _ _)]
  have hb : brownianPathLaw.map (backwardRecenteringPath u) =
      brownianPathLaw.map (stoppedBrownianPath u) := by
    rw [hEq,← Measure.map_map (measurable_stoppedBrownianPath u) (measurable_reversedBrownianPath u),
      (hasLaw_reversedBrownianPath u).map_eq]
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_shiftedBrownianPath u).aemeasurable
    (measurable_backwardRecenteringPath u).aemeasurable).mp (indepFun_shifted_backward u)
  rw [h,(hasLaw_shiftedBrownianPath u).map_eq,hb,brownianPathPairLaw,
    ← Measure.map_prod_map brownianPathLaw brownianPathLaw measurable_id (measurable_stoppedBrownianPath u),
    Measure.map_id]

/-- Observing Brownian motion relative to an interior value gives the
two-sided Brownian law, stopped to the left at the original time zero. -/
theorem map_BrownianPath_interior_recentered (u : ℝ≥0) :
    brownianPathLaw.map (fun p => twoSidedBrownianPath
      (shiftedBrownianPath u p,backwardRecenteringPath u p)) =
      brownianPathPairLaw.map (fun p => twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p)) := by
  change brownianPathLaw.map (twoSidedBrownianPath ∘
    (fun p => (shiftedBrownianPath u p,backwardRecenteringPath u p))) =
    brownianPathPairLaw.map (twoSidedBrownianPath ∘ Prod.map id (stoppedBrownianPath u))
  rw [← Measure.map_map measurable_twoSidedBrownianPath
      ((measurable_shiftedBrownianPath u).prodMk (measurable_backwardRecenteringPath u)),
    map_BrownianPath_interior_branches u,Measure.map_map measurable_twoSidedBrownianPath
      (measurable_id.prodMap (measurable_stoppedBrownianPath u))]

/-- At every point above the translated initial boundary, the recentered
branch construction gives the literal increment of the original path. -/
theorem twoSidedBrownianPath_interior_branches_apply (u : ℝ≥0) (p : C(ℝ≥0,ℝ))
    {x : ℝ} (hx : -(u:ℝ) ≤ x) :
    twoSidedBrownianPath (shiftedBrownianPath u p,backwardRecenteringPath u p) x =
      p ((u:ℝ)+x).toNNReal-p u := by
  by_cases hx₀ : 0 ≤ x
  · have h := twoSidedBrownianPath_nonneg (shiftedBrownianPath u p,backwardRecenteringPath u p) x.toNNReal
    rw [Real.coe_toNNReal _ hx₀] at h
    rw [h]
    change p (u+x.toNNReal)-p u-(p (u+0)-p u) = _
    rw [add_zero,sub_self,sub_zero]
    congr 2
    apply NNReal.eq
    push_cast
    rw [Real.coe_toNNReal _ hx₀,Real.coe_toNNReal _ (by linarith [u.coe_nonneg])]
  · have hx' : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx₀)
    have hu : (-x).toNNReal ≤ u := by
      apply (NNReal.coe_le_coe).mp
      rw [Real.coe_toNNReal _ hx']
      linarith
    have h := twoSidedBrownianPath_nonpos (shiftedBrownianPath u p,backwardRecenteringPath u p) (-x).toNNReal
    rw [Real.coe_toNNReal _ hx',neg_neg] at h
    rw [h]
    change p (u-min u (-x).toNNReal)-p u-(p (u-min u 0)-p u) = _
    rw [min_zero,tsub_zero,sub_self,sub_zero,min_eq_right hu]
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_sub hu,Real.coe_toNNReal _ hx',Real.coe_toNNReal _ (by linarith),sub_neg_eq_add]

/-- On the same range the stopped two-sided path agrees with the
unrestricted two-sided path. -/
theorem twoSidedBrownianPath_stopped_apply (u : ℝ≥0) (p : BrownianPathPair)
    {x : ℝ} (hx : -(u:ℝ) ≤ x) :
    twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p) x = twoSidedBrownianPath p x := by
  have h : (-x).toNNReal ≤ u := (Real.toNNReal_mono (show -x ≤ (u:ℝ) by linarith)).trans_eq
    Real.toNNReal_coe
  by_cases hx₀ : 0 ≤ x
  · have h₀ := twoSidedBrownianPath_nonneg (Prod.map id (stoppedBrownianPath u) p) x.toNNReal
    have h₁ := twoSidedBrownianPath_nonneg p x.toNNReal
    rw [Real.coe_toNNReal _ hx₀] at h₀ h₁
    rw [h₀,h₁]
    rfl
  · have hx' : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx₀)
    have h₀ := twoSidedBrownianPath_nonpos (Prod.map id (stoppedBrownianPath u) p) (-x).toNNReal
    have h₁ := twoSidedBrownianPath_nonpos p (-x).toNNReal
    rw [Real.coe_toNNReal _ hx',neg_neg] at h₀ h₁
    rw [h₀,h₁]
    change p.2 (min u (-x).toNNReal)-p.2 (min u 0) = _
    rw [min_eq_right h,min_zero]

end HalfSpaceKPZ
