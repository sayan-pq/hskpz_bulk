import AggarwalHuang.StieltjesTailUniformStability
import AggarwalHuang.UniformStieltjesDensity

/-!
# Actual convolution density derivatives on a positive-density band

The tail envelope supplies uniform characteristic stability.  The
actual subordination boundary therefore gives uniform bounds for all
density derivatives wherever the density has a fixed positive lower
bound and the observation coordinate stays in a fixed bounded band.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem semicircleConvolutionDensity_eq_subordination_im
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    semicircleConvolutionDensity μ hμ hτ y=(stieltjesSubordination μ hμ hτ (y:ℂ)).im/(Real.pi*τ) := by
  rw [semicircleConvolutionDensity_eq_verticalRoot]
  simp only [stieltjesSubordination,Complex.ofReal_im,lt_self_iff_false,if_false,
    stieltjesBoundaryPoint,stieltjesSpectralPoint_im,mul_comm τ Real.pi]

theorem exists_uniform_semicircle_density_derivatives_of_tail
    (n : ℕ) {β T A B η : ℝ} (hβ : 0 < β) (hT : 0 < T) (hA : 1 ≤ A)
    (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C > 0,∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ R : ℝ}
      (hτ : 0 < τ),β ≤ τ → τ ≤ T →
      (∀ᵐ x : ℝ ∂μ,|x| ≤ R) →
      (∀ y : ℝ,(semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi y) ≤
        B*(max 1 (-y))^(3/2:ℝ)) →
      ∀ U : Set ℝ,IsOpen U → U ⊆ Icc (-A) A →
        (∀ y ∈ U,η ≤ semicircleConvolutionDensity μ hμ hτ y) →
        HasBoundedDerivatives n C (semicircleConvolutionDensity μ hμ hτ) U := by
  obtain ⟨D,H,α,hD,hH,hα,hStable⟩ := exists_stieltjes_boundary_uniform_stability hB hT hA
  let δ := Real.pi*β*η
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨C,hC,hDeriv⟩ := exists_uniform_stieltjes_density_derivatives n hβ hδ hα (Real.sqrt_nonneg H)
  refine ⟨C,hC,?_⟩
  intro μ _ hμ τ R hτ hβτ hτT hR hTail U hU hBand hDensity
  let w (y : ℝ) := stieltjesSubordination μ hμ hτ (y:ℂ)
  have hCont : Continuous w := (continuous_stieltjesSubordination μ hμ hτ).comp Complex.continuous_ofReal
  have hImPos (y : ℝ) (hy : y ∈ U) : 0 < (w y).im := by
    have hLower := hDensity y hy
    rw [semicircleConvolutionDensity_eq_subordination_im] at hLower
    exact (mul_pos hη (mul_pos Real.pi_pos hτ)).trans_le
      ((le_div_iff₀ (mul_pos Real.pi_pos hτ)).mp hLower)
  have hActual (y : ℝ) : w y=stieltjesSpectralPoint
      (stieltjesSubordinationReal μ hμ hτ (y:ℂ))
      (stieltjesVerticalRoot μ τ⁻¹ (stieltjesSubordinationReal μ hμ hτ (y:ℂ))) := by
    simp only [w,stieltjesSubordination,Complex.ofReal_im,lt_self_iff_false,if_false,stieltjesBoundaryPoint]
  have hPoint (y : ℝ) (hy : y ∈ U) :
      (w y).im^2 ≤ H ∧ α*(w y).im^2 ≤ ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w y)‖ := by
    have h := hStable μ hμ hτ hτT hR hTail y (hBand hy)
    dsimp only at h
    have hIm : (w y).im=stieltjesVerticalRoot μ τ⁻¹ (stieltjesSubordinationReal μ hμ hτ (y:ℂ)) := by
      rw [hActual,stieltjesSpectralPoint_im]
    rw [←hIm] at h
    have hResult := h (hImPos y hy)
    rw [hIm] at hResult
    simpa only [←hActual,hIm] using hResult
  have hHeight (y : ℝ) (hy : y ∈ U) : (w y).im ∈ Icc δ (Real.sqrt H) := by
    have hLower := hDensity y hy
    rw [semicircleConvolutionDensity_eq_subordination_im] at hLower
    have hMult := (le_div_iff₀ (mul_pos Real.pi_pos hτ)).mp hLower
    have hTime := mul_le_mul_of_nonneg_left hβτ (mul_nonneg Real.pi_pos.le hη.le)
    refine ⟨?_,?_⟩
    · dsimp only [δ]
      nlinarith only [hMult,hTime]
    · exact (Real.le_sqrt (hImPos y hy).le hH).mpr (hPoint y hy).1
  have hResult := hDeriv μ τ hβτ w U hU hCont.continuousOn hHeight
    (fun y _ => stieltjesCharacteristic_subordination_eq μ hμ hτ (by simp))
    (fun y hy => (hPoint y hy).2)
  have hEq : (fun y => (w y).im/(Real.pi*τ))=semicircleConvolutionDensity μ hμ hτ := by
    funext y
    exact (semicircleConvolutionDensity_eq_subordination_im μ hμ hτ y).symm
  rwa [hEq] at hResult

end
end AggarwalHuang
