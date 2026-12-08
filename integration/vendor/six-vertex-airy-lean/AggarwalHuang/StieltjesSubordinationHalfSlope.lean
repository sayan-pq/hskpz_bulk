import AggarwalHuang.StieltjesSubordinationSlope

/-!
# A universal lower bound for the horizontal subordination slope

An inverse point of the unit disk lies in the half-plane with real
part at least one half.  The actual Stieltjes derivative has precisely
this form, by the interior height equation.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem half_le_re_one_sub_inv_of_norm_lt_one {b : ℂ} (hb : ‖b‖ < 1) :
    (1/2:ℝ) ≤ ((1-b)⁻¹).re := by
  have hNZ : (1:ℂ)-b ≠ 0 := by
    intro h
    have hEq : b=1 := (sub_eq_zero.mp h).symm
    rw [hEq,norm_one] at hb
    exact (lt_irrefl _ hb)
  have hDen : 0 < Complex.normSq (1-b) := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hNZ)
  have hBSq : b.re^2+b.im^2 ≤ 1 := by
    have hNorm := Complex.sq_norm b
    rw [Complex.normSq_apply] at hNorm
    nlinarith only [hNorm,hb,norm_nonneg b]
  rw [Complex.inv_re]
  apply (le_div_iff₀ hDen).mpr
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,zero_sub]
  nlinarith only [hBSq]

theorem norm_tau_stieltjesInverseSquareIntegral_subordination_lt_one
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 < z.im) :
    ‖(τ:ℂ)*stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτ z)‖ < 1 := by
  let w := stieltjesSubordination μ hμ hτ z
  have hW : w=stieltjesInteriorPoint μ τ (stieltjesSubordinationReal μ hμ hτ z) z.im := if_pos hz
  obtain ⟨_hw,_,_hIntegrable,hI⟩ := admissible_stieltjesInteriorPoint μ hμ hτ
    (stieltjesSubordinationReal μ hμ hτ z) hz
  rw [←hW] at hI
  have hInv : ‖stieltjesInverseSquareIntegral μ w‖ ≤ ∫ x : ℝ,‖((x:ℂ)-w)⁻¹‖^2 ∂μ := by
    unfold stieltjesInverseSquareIntegral
    have h := norm_integral_le_integral_norm (μ := μ) (fun x : ℝ => (((x:ℂ)-w)⁻¹)^2)
    simpa only [norm_pow] using h
  change ‖(τ:ℂ)*stieltjesInverseSquareIntegral μ w‖ < 1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le]
  exact ((mul_le_mul_of_nonneg_left hInv hτ.le).trans_lt (mul_lt_mul_of_pos_left hI hτ)).trans_eq
    (mul_inv_cancel₀ hτ.ne')

theorem half_le_re_stieltjesSubordination_derivative
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 < η) (y : ℝ) :
    (1/2:ℝ) ≤ ((1-(τ:ℂ)*stieltjesInverseSquareIntegral μ
      (stieltjesSubordination μ hμ hτ (stieltjesSpectralPoint y η)))⁻¹).re :=
  half_le_re_one_sub_inv_of_norm_lt_one
    (norm_tau_stieltjesInverseSquareIntegral_subordination_lt_one μ hμ hτ (by simpa using hη))

end
end AggarwalHuang
