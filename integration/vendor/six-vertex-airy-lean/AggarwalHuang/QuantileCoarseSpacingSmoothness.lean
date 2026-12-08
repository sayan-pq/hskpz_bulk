import AggarwalHuang.QuantileCoarseSpacingLowerDensity
import AggarwalHuang.OpenQuantileDerivativeBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth actual quantiles from coarse spacing

The density measure gives its tail derivative and inverse quantile
identities. Coarse spacing and the cubic derivative estimate give the
positive lower density on the quantile image. Smoothness and uniform
higher derivative bounds then follow on the actual open density
superlevel set, without a connected positive spatial interval.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Topology

noncomputable section

theorem hasDerivAt_density_tail {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hInt : Integrable ρ volume) (hNonneg : ∀ t,0 ≤ ρ t)
    (hν : ν=volume.withDensity (fun t => ENNReal.ofReal (ρ t))) (x : ℝ) :
    HasDerivAt (fun t => ν.real (Ici t)) (-ρ x) x := by
  have hEq : (fun t => ν.real (Ici t))=(fun t => ν.real (Ici 0)-∫ z in 0..t,ρ z) := by
    funext t
    rcases le_total 0 t with ht | ht
    · have h := density_intervalIntegral_eq_tail_sub hInt hNonneg hν ht
      linarith only [h]
    · have h := density_intervalIntegral_eq_tail_sub hInt hNonneg hν ht
      rw [intervalIntegral.integral_symm 0 t] at h
      linarith only [h]
  rw [hEq]
  exact (intervalIntegral.integral_hasDerivAt_right (hρ.intervalIntegrable 0 x)
    hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt).const_sub _

theorem density_tail_upperTailQuantile_inverse_on_positive_levels
    {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hν : ν=volume.withDensity (fun t => ENNReal.ofReal (ρ t)))
    {a b y : ℝ} (hSupp : ∀ t ∉ Icc a b,ρ t=0) (hy : 0 < y) (hyMass : y ≤ ν.real univ) :
    ν.real (Ici (upperTailQuantile (fun t => ν.real (Ici t)) y))=y := by
  obtain ⟨D,hD⟩ := (isCompact_Icc.image hρ).bddAbove
  have hBound : ∀ t,ρ t ≤ max 0 D := by
    intro t
    by_cases ht : t ∈ Icc a b
    · exact (hD (mem_image_of_mem ρ ht)).trans (le_max_right _ _)
    · rw [hSupp t ht]
      exact le_max_left _ _
  have hTailContinuous := boundedDensity_tail_continuous hν (le_max_left 0 D) hBound
  have hLevels := upperTailQuantile_levels_of_compact_support (density_support_zero hν hSupp) hy hyMass
  exact upperTailQuantile_attains_level hTailContinuous hLevels.1 hLevels.2

/-- Uniform quantile smoothness follows from the original coarse
spacing and density derivative estimates. The only higher smoothness
premise concerns the density on its actual positive superlevel set. -/
theorem exists_uniform_upperTailQuantile_smoothness_of_coarse_spacing
    (n : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ A > 0,∀ {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ : ℝ → ℝ}
      {a b C ε₀ lo hi : ℝ},Continuous ρ → Integrable ρ volume → (∀ t,0 ≤ ρ t) →
      ν=volume.withDensity (fun t => ENNReal.ofReal (ρ t)) →
      (∀ t ∉ Icc a b,ρ t=0) → 0 ≤ C → 0 < ε₀ → 0 < lo → hi ≤ ν.real univ →
      (∀ t ∈ Icc a b,0 < ρ t →
        DifferentiableAt ℝ ρ t ∧ |deriv ρ t| ≤ C/(ρ t)^2) →
      (∀ u ∈ Icc lo hi,∀ v ∈ Icc lo hi,ε₀ ≤ |v-u| →
        |upperTailQuantile (fun t => ν.real (Ici t)) v-
          upperTailQuantile (fun t => ν.real (Ici t)) u| ≤ R*|v-u|) →
      3*C*(R*ε₀) ≤ (R⁻¹)^3/2 →
      HasBoundedDerivatives n B ρ {x | 1/(4*R) < ρ x} →
      ContDiffOn ℝ ((n:WithTop ℕ∞)+1)
          (upperTailQuantile (fun t => ν.real (Ici t))) (Ioo lo (hi-ε₀)) ∧
        ∀ j ≤ n,∀ y ∈ Ioo lo (hi-ε₀),
          |iteratedDeriv (j+1) (upperTailQuantile (fun t => ν.real (Ici t))) y| ≤ A := by
  have hη : 0 < 1/(2*R) := by positivity
  obtain ⟨A,hA,hBound⟩ := exists_uniform_upperTailQuantile_derivative_bound_of_image_lower n hB hη
  refine ⟨A,hA,?_⟩
  intro ν _ ρ a b C ε₀ lo hi hρ hInt hNonneg hν hSupp hC hε₀ hLo hHi hd hCoarse hScale hDensity
  have hEtaScale : (1/(2*R))/2=1/(4*R) := by ring
  have hLower := density_lower_at_upperTailQuantile_of_coarse_spacing hρ hInt hNonneg hν hSupp
    hC hR hε₀ hLo hHi hd hCoarse hScale
  have hAnti : Antitone (fun t => ν.real (Ici t)) := by
    intro u v huv
    exact measureReal_mono (Ici_subset_Ici.mpr huv) (measure_ne_top _ _)
  apply hBound hρ isOpen_Ioo hAnti (by simpa only [hEtaScale] using hDensity)
    (fun x _ => hasDerivAt_density_tail hρ hInt hNonneg hν x)
    (fun y hy => hLower y ⟨hy.1.le,hy.2.le⟩)
  intro y hy
  apply density_tail_upperTailQuantile_inverse_on_positive_levels hρ hν hSupp (hLo.trans hy.1)
  exact (by linarith only [hy.2,hε₀] : y ≤ hi).trans hHi

end
end AggarwalHuang
