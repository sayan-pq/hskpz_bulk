import AggarwalHuang.ContinuousDensityTail

/-!
# A continuous density tail formula valid past its upper edge
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal Interval

noncomputable section

theorem withDensity_ofReal_real_Ioi_eq_min_intervalIntegral {f : ℝ → ℝ}
    (hf : Integrable f volume) (hNonneg : ∀ y,0≤f y) {E : ℝ}
    (hEdge : ∀ y≥E,f y=0) (x : ℝ) :
    (volume.withDensity (fun y => ENNReal.ofReal (f y))).real (Ioi x)=∫ y in min x E..E,f y := by
  by_cases hx : x≤E
  · rw [min_eq_left hx]
    exact withDensity_ofReal_real_Ioi_eq_intervalIntegral hf hNonneg hx hEdge
  · have hEx : E≤x := (lt_of_not_ge hx).le
    rw [min_eq_right hEx,intervalIntegral.integral_same,measureReal_def,
      withDensity_apply _ measurableSet_Ioi,
      ←ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hNonneg),
      ENNReal.toReal_ofReal (integral_nonneg hNonneg)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => hEdge y (hEx.trans hy.le)

theorem semicircleFreeConvolutionMeasure_tail_eq_min_density_integral
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ≠0) {τ R E : ℝ}
    (hτ : 0<τ) (hR : ∀ᵐ y ∂μ,|y|≤R)
    (hEdge : ∀ y≥E,semicircleConvolutionDensity μ hμ hτ y=0) (x : ℝ) :
    (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi x)=
      ∫ y in min x E..E,semicircleConvolutionDensity μ hμ hτ y := by
  exact withDensity_ofReal_real_Ioi_eq_min_intervalIntegral
    ((continuous_semicircleConvolutionDensity μ hμ hτ).integrable_of_hasCompactSupport
      (hasCompactSupport_semicircleConvolutionDensity μ hμ hτ hR))
    (semicircleConvolutionDensity_nonneg μ hμ hτ) hEdge x

end
end AggarwalHuang
