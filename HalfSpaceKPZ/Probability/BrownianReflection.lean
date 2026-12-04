module

public import HalfSpaceKPZ.Probability.BrownianContinuous
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.Ring

/-! # Reflection of Brownian paths at deterministic times -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Reflect a process about its value at `u`, after time `u`. -/
@[expose] noncomputable def reflectAfter (B : ℝ≥0 → Ω → ℝ) (u t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ u then B t ω else 2 * B u ω - B t ω

/-- The deterministic-time reflection of a pre-Brownian process has the same
finite-dimensional laws. -/
theorem isPreBrownianReal_reflectAfter (hB : IsPreBrownianReal B P) (u : ℝ≥0) :
    IsPreBrownianReal (reflectAfter B u) P := by
  classical
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ ?_ ?_
  · apply hB.isGaussianProcess.of_isGaussianProcess
    intro t
    let S : Finset ℝ≥0 := {u, t}
    let U : S := ⟨u, by simp [S]⟩
    let T : S := ⟨t, by simp [S]⟩
    by_cases htu : t ≤ u
    · refine ⟨S, ContinuousLinearMap.proj T, fun ω ↦ ?_⟩
      simp only [reflectAfter, ite_eq_left htu]
      rfl
    · refine ⟨S, (2 : ℝ) • ContinuousLinearMap.proj U - ContinuousLinearMap.proj T, fun ω ↦ ?_⟩
      simp only [reflectAfter, ite_eq_right htu, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      rfl
  · intro t
    by_cases htu : t ≤ u
    · simp only [reflectAfter, ite_eq_left htu, hB.integral_eval]
    · simp only [reflectAfter, ite_eq_right htu]
      rw [integral_sub ((hB.integrable_eval u).const_mul _) (hB.integrable_eval t),
        integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_self]
  · intro s t hst
    have h₂ r := (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
    change cov[fun ω ↦ if s ≤ u then B s ω else 2 * B u ω - B s ω,
      fun ω ↦ if t ≤ u then B t ω else 2 * B u ω - B t ω; P] = (s : ℝ)
    by_cases htu : t ≤ u
    · simp only [ite_eq_left (hst.trans htu), ite_eq_left htu, hB.covariance_fun_eval,
        min_eq_left hst]
    · have hut : u ≤ t := le_of_not_ge htu
      by_cases hsu : s ≤ u
      · simp only [ite_eq_left hsu, ite_eq_right htu]
        rw [covariance_fun_sub_right (h₂ s) ((h₂ u).const_mul _) (h₂ t), covariance_const_mul_right,
          hB.covariance_fun_eval, hB.covariance_fun_eval, min_eq_left hsu, min_eq_left hst]
        ring
      · have hus : u ≤ s := le_of_not_ge hsu
        simp only [ite_eq_right hsu, ite_eq_right htu]
        rw [covariance_fun_sub_fun_sub ((h₂ u).const_mul _) (h₂ s) ((h₂ u).const_mul _) (h₂ t)]
        simp only [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_fun_eval,
          min_self, min_eq_left hut, min_eq_right hus, min_eq_left hst]
        ring

omit [MeasurableSpace Ω] in
theorem continuous_reflectAfter (u : ℝ≥0) {ω : Ω} (h : Continuous (fun t ↦ B t ω)) :
    Continuous (fun t ↦ reflectAfter B u t ω) := by
  unfold reflectAfter
  refine Continuous.if_le h (continuous_const.sub h) continuous_id continuous_const ?_
  intro t ht
  change t = u at ht
  subst t
  ring

/-- The Brownian reflection as a map on the continuous-path space. -/
@[expose] noncomputable def reflectBrownianPath (u : ℝ≥0) (p : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) where
  toFun t := reflectAfter (fun r (f : C(ℝ≥0, ℝ)) ↦ f r) u t p
  continuous_toFun := continuous_reflectAfter u p.continuous

theorem measurable_reflectBrownianPath (u : ℝ≥0) : Measurable (reflectBrownianPath u) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : C(ℝ≥0, ℝ) ↦ if t ≤ u then p t else 2 * p u - p t)
  by_cases h : t ≤ u
  · simpa only [ite_eq_left h] using ContinuousMap.measurable_eval (Y := ℝ) t
  · simpa only [ite_eq_right h, Pi.sub_def] using
      ((ContinuousMap.measurable_eval (Y := ℝ) u).const_mul 2).sub
        (ContinuousMap.measurable_eval (Y := ℝ) t)

/-- Reflecting Brownian paths after a fixed time preserves their continuous-path law. -/
theorem measurePreserving_reflectBrownianPath (u : ℝ≥0) :
    MeasurePreserving (reflectBrownianPath u) brownianPathLaw brownianPathLaw := by
  refine ⟨measurable_reflectBrownianPath u, ?_⟩
  have : IsFiniteMeasure (brownianPathLaw.map (reflectBrownianPath u)) :=
    brownianPathLaw.isFiniteMeasure_map _
  apply measure_eq_of_map_finset_eval_eq
  intro s
  have hs : Measurable (fun f : C(ℝ≥0, ℝ) ↦ s.restrict (⇑f)) := Measurable.of_eval
    fun j ↦ ContinuousMap.measurable_eval (Y := ℝ) (j : ℝ≥0)
  rw [Measure.map_map hs (measurable_reflectBrownianPath u)]
  let hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  exact ((isPreBrownianReal_reflectAfter hB u).hasLaw s).map_eq.trans (hB.hasLaw s).map_eq.symm

end HalfSpaceKPZ
