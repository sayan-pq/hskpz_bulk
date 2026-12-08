import AggarwalHuang.DysonCappedLeftCoreExteriorCountContinuity

/-! # Exterior count continuity on actual native images avoiding the source nodes -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem DysonContourArc.continuousOn_exterior_count_of_image_avoids
    {m : ℕ} (x : Fin (m+1) → ℝ) {t a b : ℝ} (ht : 0 < t)
    (E c : ℝ) (U : DysonContourArc a b)
    (hRe : ∀ p ∈ Icc a b,(U.path p).re<c)
    (hNodes : ∀ p ∈ Icc a b,∀ i,U.path p ≠ (x i : ℂ)) :
    ContinuousOn (fun z => I*dysonVerticalCountKernel x t E c z) (U.path '' Icc a b) := by
  rintro z ⟨p,hp,rfl⟩
  have hNZ := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E (U.path p) (hNodes p hp)
  have hInv := ((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E).continuous.continuousAt).inv₀ hNZ
  exact (continuousAt_const.mul (hInv.mul
    (continuousAt_integral_gaussian_vertical_doublePole (dysonStartingPolynomial x) ht E c (hRe p hp)))).continuousWithinAt

end
end AggarwalHuang
