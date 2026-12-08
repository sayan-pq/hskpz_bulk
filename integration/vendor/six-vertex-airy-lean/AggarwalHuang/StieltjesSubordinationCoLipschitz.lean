import AggarwalHuang.StieltjesSubordinationModulus

/-!
# A complex co-Lipschitz estimate for actual subordination

The resolvent identity and the two admissibility bounds show that the
characteristic residual between any two subordination points has norm at
most their separation.  This proves both a projection inequality and the
universal co-Lipschitz estimate directly on the closed upper half-plane.
No boundedness or regularity of the source measure is needed.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- The characteristic residual is bounded by the separation of its
actual subordination points, including real spectral observations. -/
theorem norm_stieltjesSubordination_sub_residual_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    ‖(stieltjesSubordination μ hμ hτ w-stieltjesSubordination μ hμ hτ z)-(w-z)‖ ≤
      ‖stieltjesSubordination μ hμ hτ w-stieltjesSubordination μ hμ hτ z‖ := by
  let Z := stieltjesSubordination μ hμ hτ z
  let W := stieltjesSubordination μ hμ hτ w
  have hZ := stieltjesCharacteristic_subordination_eq μ hμ hτ hz
  have hW := stieltjesCharacteristic_subordination_eq μ hμ hτ hw
  have hResidual : (W-Z)-(w-z) = (τ:ℂ)*(stieltjesTransform μ W-stieltjesTransform μ Z) := by
    dsimp only [stieltjesCharacteristic] at hZ hW
    dsimp only [Z,W]
    linear_combination hW-hZ
  obtain ⟨hZA,hZI,hZJ⟩ := admissible_stieltjesSubordination μ hμ hτ z
  obtain ⟨hWA,hWI,hWJ⟩ := admissible_stieltjesSubordination μ hμ hτ w
  have hZJ' : (∫ x : ℝ, ‖((x:ℂ)-Z)⁻¹‖^2 ∂μ) ≤ τ⁻¹ := by
    rw [← _root_.one_div]
    exact (le_div_iff₀ hτ).mpr (by simpa only [mul_comm,Z] using hZJ)
  have hWJ' : (∫ x : ℝ, ‖((x:ℂ)-W)⁻¹‖^2 ∂μ) ≤ τ⁻¹ := by
    rw [← _root_.one_div]
    exact (le_div_iff₀ hτ).mpr (by simpa only [mul_comm,W] using hWJ)
  have hTransform := norm_stieltjesTransform_sub_le_of_square_bounds μ
    hZA hWA hZI hWI hZJ' hWJ'
  change ‖(W-Z)-(w-z)‖ ≤ ‖W-Z‖
  rw [hResidual,norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le]
  exact (mul_le_mul_of_nonneg_left hTransform hτ.le).trans_eq
    (by rw [← mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul])

/-- Strong monotonicity of the actual complex subordination map, in the
direction of the spectral observation increment. -/
theorem stieltjesSubordination_projection_lower_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    ‖w-z‖^2/2 ≤ ((stieltjesSubordination μ hμ hτ w-
      stieltjesSubordination μ hμ hτ z)*conj (w-z)).re := by
  let a := stieltjesSubordination μ hμ hτ w-stieltjesSubordination μ hμ hτ z
  let b := w-z
  have hNorm : ‖a-b‖ ≤ ‖a‖ := norm_stieltjesSubordination_sub_residual_le μ hμ hτ hz hw
  have hSq := mul_self_le_mul_self (norm_nonneg _) hNorm
  simp only [← pow_two,Complex.sq_norm] at hSq
  rw [Complex.sq_norm]
  change Complex.normSq b/2 ≤ (a*conj b).re
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im] at hSq ⊢
  nlinarith only [hSq]

/-- Any two spectral observations in the closed upper half-plane are
separated by at most twice the separation of their subordination points. -/
theorem norm_sub_le_two_mul_norm_stieltjesSubordination_sub
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    ‖w-z‖ ≤ 2*‖stieltjesSubordination μ hμ hτ w-
      stieltjesSubordination μ hμ hτ z‖ := by
  let a := stieltjesSubordination μ hμ hτ w-stieltjesSubordination μ hμ hτ z
  have hResidual : ‖a-(w-z)‖ ≤ ‖a‖ :=
    norm_stieltjesSubordination_sub_residual_le μ hμ hτ hz hw
  have hTriangle := norm_sub_le a (a-(w-z))
  rw [sub_sub_cancel] at hTriangle
  linarith only [hTriangle,hResidual]

end
end AggarwalHuang
