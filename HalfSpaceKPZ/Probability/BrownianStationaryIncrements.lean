module

public import HalfSpaceKPZ.Probability.BrownianPathVersion
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Forward and backward Brownian spatial increments -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- The forward increments from a fixed location. -/
@[expose] def shiftedBrownianPath (u : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) where
  toFun y := p (u+y)-p u
  continuous_toFun := (p.continuous.comp (continuous_const.add continuous_id)).sub continuous_const

theorem measurable_shiftedBrownianPath (u : ℝ≥0) : Measurable (shiftedBrownianPath u) :=
  ContinuousMap.measurable_iff_eval.mpr fun y ↦
    (ContinuousMap.measurable_eval (Y := ℝ) (u+y)).sub (ContinuousMap.measurable_eval (Y := ℝ) u)

theorem hasLaw_shiftedBrownianPath (u : ℝ≥0) : HasLaw (shiftedBrownianPath u) brownianPathLaw brownianPathLaw :=
  hasLaw_brownianPath_of_isPreBrownianReal (shiftedBrownianPath u) (measurable_shiftedBrownianPath u)
    (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.shift u)

/-- Backward increments from `u` up to length `u`, followed by the
negative Brownian increments after `u`. This extends the reversed
segment to one continuous path on the entire half-line. -/
@[expose] def reversedBrownianPath (u : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) where
  toFun y := p (u-y)-p (max u y)
  continuous_toFun := by
    have h : Continuous (fun y : ℝ≥0 ↦ u-y) := by
      simp only [NNReal.sub_def]
      exact continuous_real_toNNReal.comp (continuous_const.sub continuous_subtypeVal)
    exact (p.continuous.comp h).sub (p.continuous.comp (continuous_const.max continuous_id))

theorem measurable_reversedBrownianPath (u : ℝ≥0) : Measurable (reversedBrownianPath u) :=
  ContinuousMap.measurable_iff_eval.mpr fun y ↦
    (ContinuousMap.measurable_eval (Y := ℝ) (u-y)).sub (ContinuousMap.measurable_eval (Y := ℝ) (max u y))

theorem hasLaw_reversedBrownianPath (u : ℝ≥0) :
    HasLaw (reversedBrownianPath u) brownianPathLaw brownianPathLaw := by
  classical
  let B := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  refine hasLaw_brownianPath_of_isPreBrownianReal _ (measurable_reversedBrownianPath u) ?_
  apply IsGaussianProcess.isPreBrownianReal_of_covariance
  · apply B.isGaussianProcess.of_isGaussianProcess
    intro s
    let I : Finset ℝ≥0 := {u-s,max u s}
    refine ⟨I,ContinuousLinearMap.proj ⟨u-s,by simp [I]⟩ -
      ContinuousLinearMap.proj ⟨max u s,by simp [I]⟩,?_⟩
    intro p
    rfl
  · intro s
    change (∫ p, p (u-s)-p (max u s) ∂brownianPathLaw) = 0
    rw [integral_sub (B.integrable_eval _) (B.integrable_eval _),B.integral_eval,B.integral_eval,sub_self]
  · intro s t hst
    have hLp (y : ℝ≥0) := (B.isGaussianProcess.hasGaussianLaw_eval y).memLp_two
    change cov[fun p ↦ p (u-s)-p (max u s),fun p ↦ p (u-t)-p (max u t); brownianPathLaw] = (s : ℝ)
    rw [covariance_fun_sub_fun_sub (hLp _) (hLp _) (hLp _) (hLp _)]
    simp only [B.covariance_fun_eval]
    by_cases ht : t ≤ u
    · have hs := hst.trans ht
      have h₁ : u-t ≤ u-s := tsub_le_tsub_left hst u
      have h₂ : u-s ≤ u := tsub_le_self
      have h₃ : u-t ≤ u := tsub_le_self
      simp only [max_eq_left hs,max_eq_left ht,min_eq_right h₁,min_eq_left h₂,min_eq_right h₃,min_self]
      rw [NNReal.coe_sub hs]
      ring
    · have ht' := le_of_not_ge ht
      by_cases hs : s ≤ u
      · have h₁ : u-s ≤ t := tsub_le_self.trans ht'
        simp only [max_eq_left hs,max_eq_right ht',tsub_eq_zero_of_le ht',min_zero,
          NNReal.coe_zero,min_eq_left h₁,min_eq_left ht']
        rw [NNReal.coe_sub hs]
        ring
      · have hs' := le_of_not_ge hs
        simp only [max_eq_right hs',max_eq_right ht',tsub_eq_zero_of_le hs',tsub_eq_zero_of_le ht',
          min_zero,zero_min,NNReal.coe_zero,min_eq_left hst,sub_self,zero_add]

end HalfSpaceKPZ
