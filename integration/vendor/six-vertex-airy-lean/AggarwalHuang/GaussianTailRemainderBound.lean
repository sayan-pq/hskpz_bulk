import AggarwalHuang.DysonGaussianTailRemainder

/-!
# Complex integrands dominated by the outer descent-tail majorant
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem norm_integral_le_of_gaussian_descent_tail {N C : ℝ} (hN : 1≤N) (hC : 0≤C)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ioi (1/8:ℝ))))
    (hBound : ∀ᵐ a ∂((volume : Measure ℝ).restrict (Ioi (1/8:ℝ))),
      ‖f a‖≤C*(N*(a+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2)))) :
    IntegrableOn f (Ioi (1/8:ℝ)) ∧ ‖∫ a in Ioi (1/8:ℝ), f a‖≤C*646400 := by
  obtain ⟨hGI,hGInt⟩ := integrableOn_gaussian_descent_tail_prefactor hN
  have hI : IntegrableOn f (Ioi (1/8:ℝ)) := (hGI.const_mul C).mono' hf hBound
  refine ⟨hI,(norm_integral_le_of_norm_le (hGI.const_mul C) hBound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hGInt hC

end
end AggarwalHuang
