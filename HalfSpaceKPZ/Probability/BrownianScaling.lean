module

public import HalfSpaceKPZ.Probability.BrownianPathVersion
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Brownian scaling on the continuous path space -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ

/-- A spatial change of scale by `c` and temporal change by `c²`. -/
@[expose] noncomputable def scaledBrownianPath (c : ℝ≥0) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) where
  toFun t := (c:ℝ)⁻¹*p (c^2*t)
  continuous_toFun := (p.continuous.comp (continuous_const.mul continuous_id)).const_mul _

theorem measurable_scaledBrownianPath (c : ℝ≥0) : Measurable (scaledBrownianPath c) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ (ContinuousMap.measurable_eval (Y := ℝ) (c^2*t)).const_mul _

/-- Brownian scaling preserves the full law on continuous paths. -/
theorem hasLaw_scaledBrownianPath {c : ℝ≥0} (hc : 0 < c) :
    HasLaw (scaledBrownianPath c) brownianPathLaw brownianPathLaw := by
  classical
  let B := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  refine hasLaw_brownianPath_of_isPreBrownianReal _ (measurable_scaledBrownianPath c) ?_
  apply IsGaussianProcess.isPreBrownianReal_of_covariance
  · apply B.isGaussianProcess.of_isGaussianProcess
    intro t
    let S : Finset ℝ≥0 := {c^2*t}
    refine ⟨S,(c:ℝ)⁻¹ • ContinuousLinearMap.proj ⟨c^2*t,by simp [S]⟩,?_⟩
    intro p
    rfl
  · intro t
    change (∫ p, (c:ℝ)⁻¹*p (c^2*t) ∂brownianPathLaw) = 0
    rw [integral_const_mul,B.integral_eval,mul_zero]
  · intro s t hst
    change cov[fun p ↦ (c:ℝ)⁻¹*p (c^2*s),fun p ↦ (c:ℝ)⁻¹*p (c^2*t); brownianPathLaw] = (s:ℝ)
    rw [covariance_const_mul_left,covariance_const_mul_right,B.covariance_fun_eval,min_eq_left (by gcongr),
      NNReal.coe_mul,NNReal.coe_pow]
    have hc₀ : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp

end HalfSpaceKPZ
