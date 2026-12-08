import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Accepted and rejected realizations give convergence to the indicator of
the limiting avoidance event. A null equality case can be discarded via the
almost-everywhere hypotheses. -/
theorem ae_tendsto_acceptance_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Set Ω) (w : ℕ → Ω → ℝ)
    (hOn : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᶠ n in atTop, w n ω = 1)
    (hOff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᶠ n in atTop, w n ω = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) ω)) := by
  classical
  filter_upwards [hOn, hOff] with ω hω hω'
  by_cases h : ω ∈ A
  · rw [Set.indicator_of_mem h]
    exact tendsto_const_nhds.congr' (EventuallyEq.symm (hω h))
  · rw [Set.indicator_of_notMem h]
    exact tendsto_const_nhds.congr' (EventuallyEq.symm (hω' h))

/-- Convergence of the bridge normalizing constants when the bounded
interaction weights converge to the avoidance indicator. -/
theorem tendsto_acceptance_normalizer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Set Ω) (hA : MeasurableSet A) (w : ℕ → Ω → ℝ)
    (hMeas : ∀ n, AEStronglyMeasurable (w n) μ)
    (hBounds : ∀ n, ∀ᵐ ω ∂μ, w n ω ∈ Icc 0 1)
    (hLim : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) ω))) :
    Tendsto (fun n => ∫ ω, w n ω ∂μ) atTop (𝓝 (μ.real A)) := by
  have h := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hMeas
    (integrable_const _) (fun n => (hBounds n).mono fun _ h =>
      (Real.norm_of_nonneg h.1).symm ▸ h.2) hLim
  rwa [integral_indicator hA, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ] at h

/-- The deterministic bounded-convergence step for discrete Gibbs bridges
coupled to their path limit. The denominator converges to the nonzero
avoidance probability, and the normalized tests converge to conditioning
on the limiting avoidance event. -/
theorem tendsto_acceptance_weighted_integral_ratio {Ω X : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set Ω) (hA : MeasurableSet A) (hPos : 0 < μ.real A)
    (x : ℕ → Ω → X) (xLim : Ω → X) (w : ℕ → Ω → ℝ)
    (hMeasX : ∀ n, Measurable (x n)) (hLimX : ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 (xLim ω)))
    (hMeasW : ∀ n, AEStronglyMeasurable (w n) μ)
    (hBounds : ∀ n, ∀ᵐ ω ∂μ, w n ω ∈ Icc 0 1)
    (hLimW : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) ω)))
    (f : X → ℝ) (hf : Continuous f) (K : ℝ) (hBound : ∀ y, |f y| ≤ K) :
    Tendsto (fun n => (∫ ω, w n ω * f (x n ω) ∂μ) / ∫ ω, w n ω ∂μ) atTop
      (𝓝 ((∫ ω in A, f (xLim ω) ∂μ) / μ.real A)) := by
  have hNorm := tendsto_acceptance_normalizer A hA w hMeasW hBounds hLimW
  have hNumer : Tendsto (fun n => ∫ ω, w n ω * f (x n ω) ∂μ) atTop
      (𝓝 (∫ ω in A, f (xLim ω) ∂μ)) := by
    have h := tendsto_integral_of_dominated_convergence
      (f := fun ω => A.indicator (fun _ => (1 : ℝ)) ω * f (xLim ω)) (fun _ => K)
      (fun n => (hMeasW n).mul ((hf.measurable.comp (hMeasX n)).aestronglyMeasurable))
      (integrable_const _) (fun n => ?_) ?_
    · have hEq : (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * f (xLim ω)) =
          A.indicator (fun ω => f (xLim ω)) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
      rwa [hEq, integral_indicator hA] at h
    · filter_upwards [hBounds n] with ω hw
      change ‖w n ω * f (x n ω)‖ ≤ K
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1]
      have hLe := mul_le_mul_of_nonneg_right hw.2 (abs_nonneg (f (x n ω)))
      exact (by simpa only [one_mul] using hLe.trans ((one_mul _).le.trans (hBound _)))
    · filter_upwards [hLimX, hLimW] with ω hx hw
      exact hw.mul ((hf.tendsto (xLim ω)).comp hx)
  exact hNumer.div hNorm hPos.ne'

end

end SixVertexJams
