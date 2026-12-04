module

public import HalfSpaceKPZ.Probability.BrownianContinuous

/-! # Two-sided continuous Brownian paths with independent branches -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace HalfSpaceKPZ

/-- Sample space for two independent continuous Brownian paths. -/
abbrev BrownianPathPair := C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)

/-- The product law used to construct two-sided Brownian motion. -/
@[expose] noncomputable def brownianPathPairLaw : Measure BrownianPathPair :=
  brownianPathLaw.prod brownianPathLaw

instance : IsProbabilityMeasure brownianPathPairLaw := inferInstanceAs
  (IsProbabilityMeasure (brownianPathLaw.prod brownianPathLaw))

/-- Join independent Brownian halves at zero. Subtracting the starting values makes
the definitions agree at zero for every continuous sample path. -/
noncomputable def twoSidedBrownianPath (p : BrownianPathPair) : C(ℝ, ℝ) where
  toFun t := (p.1 t.toNNReal - p.1 0) + (p.2 (-t).toNNReal - p.2 0)
  continuous_toFun := ((p.1.continuous.comp continuous_real_toNNReal).sub continuous_const).add
    ((p.2.continuous.comp (continuous_real_toNNReal.comp continuous_neg)).sub continuous_const)

theorem twoSidedBrownianPath_nonneg (p : BrownianPathPair) (t : ℝ≥0) :
    twoSidedBrownianPath p (t : ℝ) = p.1 t - p.1 0 := by
  change (p.1 (t : ℝ).toNNReal - p.1 0) + (p.2 (-(t : ℝ)).toNNReal - p.2 0) = _
  rw [Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.mpr t.coe_nonneg), sub_self, add_zero]

theorem twoSidedBrownianPath_nonpos (p : BrownianPathPair) (t : ℝ≥0) :
    twoSidedBrownianPath p (-(t : ℝ)) = p.2 t - p.2 0 := by
  change (p.1 (-(t : ℝ)).toNNReal - p.1 0) + (p.2 (-(-(t : ℝ))).toNNReal - p.2 0) = _
  rw [neg_neg, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.mpr t.coe_nonneg), sub_self, zero_add]

theorem twoSidedBrownianPath_zero (p : BrownianPathPair) : twoSidedBrownianPath p 0 = 0 := by
  simpa only [NNReal.coe_zero, sub_self] using twoSidedBrownianPath_nonneg p 0

theorem measurable_twoSidedBrownianPath : Measurable twoSidedBrownianPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : BrownianPathPair ↦ (p.1 t.toNNReal - p.1 0) + (p.2 (-t).toNNReal - p.2 0))
  exact (((ContinuousMap.measurable_eval _).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval _).comp measurable_fst)).add
    (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval _).comp measurable_snd))

private theorem isBrownianReal_centered_branch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Ω → C(ℝ≥0, ℝ)} (hp : MeasurePreserving p P brownianPathLaw) :
    IsBrownianReal (fun t ω ↦ p ω t - p ω 0) P where
  toIsPreBrownianReal := by
    let B (t : ℝ≥0) (ω : Ω) := p ω t
    have hB : IsPreBrownianReal B P := ⟨fun I ↦
      (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw I).comp hp.hasLaw⟩
    exact hB.congr fun t ↦ hB.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [B, hω]
  cont := ae_of_all _ fun ω ↦ (p ω).continuous.sub continuous_const

theorem isBrownianReal_twoSidedBrownianPath_nonneg :
    IsBrownianReal (fun t : ℝ≥0 ↦ fun p : BrownianPathPair ↦ twoSidedBrownianPath p (t : ℝ))
      brownianPathPairLaw := by
  simp_rw [twoSidedBrownianPath_nonneg]
  exact isBrownianReal_centered_branch (measurePreserving_fst
    (μ := brownianPathLaw) (ν := brownianPathLaw))

theorem isBrownianReal_twoSidedBrownianPath_nonpos :
    IsBrownianReal (fun t : ℝ≥0 ↦ fun p : BrownianPathPair ↦ twoSidedBrownianPath p (-(t : ℝ)))
      brownianPathPairLaw := by
  simp_rw [twoSidedBrownianPath_nonpos]
  exact isBrownianReal_centered_branch (measurePreserving_snd
    (μ := brownianPathLaw) (ν := brownianPathLaw))

/-- The positive and negative branches of the two-sided motion are independent jointly in time. -/
theorem indepFun_twoSidedBrownianPath_branches :
    IndepFun (fun p : BrownianPathPair ↦ fun t : ℝ≥0 ↦ twoSidedBrownianPath p (t : ℝ))
      (fun p : BrownianPathPair ↦ fun t : ℝ≥0 ↦ twoSidedBrownianPath p (-(t : ℝ)))
      brownianPathPairLaw := by
  let F (p : C(ℝ≥0, ℝ)) (t : ℝ≥0) := p t - p 0
  have hm : Measurable F := Measurable.of_eval fun t ↦
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0)
  simp_rw [twoSidedBrownianPath_nonneg, twoSidedBrownianPath_nonpos]
  exact indepFun_prod hm hm

end HalfSpaceKPZ
