import AggarwalHuang.StieltjesConvolutionDensity
import Mathlib.MeasureTheory.Measure.Real

/-!
# Half-line masses of a continuous density with a finite upper edge
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal Interval

noncomputable section

theorem withDensity_ofReal_real_Ioi_eq_intervalIntegral {f : ℝ → ℝ}
    (hf : Integrable f volume) (hNonneg : ∀ y, 0 ≤ f y) {x E : ℝ}
    (hx : x ≤ E) (hEdge : ∀ y ≥ E, f y = 0) :
    (volume.withDensity (fun y => ENNReal.ofReal (f y))).real (Ioi x) =
      ∫ y in x..E, f y := by
  rw [measureReal_def,withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hNonneg),
    ENNReal.toReal_ofReal (integral_nonneg hNonneg)]
  rw [intervalIntegral.integral_of_le hx]
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (μ := volume) (f := f)
    (s := Ioc x E) (t := Ioi x) measurableSet_Ioi
    (fun _ hy => hy.1)
  intro y hy
  apply hEdge
  exact le_of_not_ge (fun h => hy.2 ⟨hy.1,h⟩)

theorem semicircleFreeConvolutionMeasure_tail_eq_density_integral
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R x E : ℝ}
    (hτ : 0 < τ) (hR : ∀ᵐ y ∂μ, |y| ≤ R) (hx : x ≤ E)
    (hEdge : ∀ y ≥ E, semicircleConvolutionDensity μ hμ hτ y = 0) :
    (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi x) =
      ∫ y in x..E, semicircleConvolutionDensity μ hμ hτ y := by
  exact withDensity_ofReal_real_Ioi_eq_intervalIntegral
    ((continuous_semicircleConvolutionDensity μ hμ hτ).integrable_of_hasCompactSupport
      (hasCompactSupport_semicircleConvolutionDensity μ hμ hτ hR))
    (semicircleConvolutionDensity_nonneg μ hμ hτ) hx hEdge

end

end AggarwalHuang
