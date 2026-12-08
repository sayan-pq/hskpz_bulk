import AggarwalHuang.StieltjesSubordinationModulus

/-!
# Polynomial derivative bounds for positive-height subordination contours
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem norm_stieltjesSubordination_derivative_le_im_ratio
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 < z.im) :
    let w := stieltjesSubordination μ hμ hτ z
    ‖(1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w)⁻¹‖ ≤ w.im/z.im := by
  intro w
  let J := ∫ x : ℝ, ‖((x:ℂ)-w)⁻¹‖^2 ∂μ
  let M := stieltjesInverseSquareIntegral μ w
  have hw : 0 < w.im := stieltjesSubordination_im_pos μ hμ hτ hz
  have hM : ‖M‖ ≤ J := by
    unfold M stieltjesInverseSquareIntegral
    have h := norm_integral_le_integral_norm (μ := μ) (fun x : ℝ => (((x:ℂ)-w)⁻¹)^2)
    simpa only [norm_pow] using h
  have hChar := stieltjesCharacteristic_subordination_eq μ hμ hτ hz.le
  have hJi : (stieltjesTransform μ w).im = w.im*J := by
    rw [stieltjesTransform_im μ hw]
    dsimp only [J]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => (norm_stieltjes_resolvent_sq w x).symm
  have hIm := congrArg Complex.im hChar
  change (stieltjesCharacteristic μ τ w).im = z.im at hIm
  rw [stieltjesCharacteristic,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,hJi] at hIm
  have hDen : 1-τ*J ≤ ‖(1:ℂ)-(τ:ℂ)*M‖ := by
    have h := norm_sub_norm_le (1:ℂ) ((τ:ℂ)*M)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le] at h
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hM hτ.le) 1).trans h
  have hEta : z.im ≤ w.im*‖(1:ℂ)-(τ:ℂ)*M‖ := by
    have h := mul_le_mul_of_nonneg_left hDen hw.le
    nlinarith only [h,hIm]
  have hDenPos : 0 < ‖(1:ℂ)-(τ:ℂ)*M‖ :=
    pos_of_mul_pos_right (hz.trans_le hEta) hw.le
  rw [norm_inv,inv_eq_one_div]
  exact (div_le_div_iff₀ hDenPos hz).mpr (by simpa only [one_mul,mul_one,mul_comm] using hEta)

theorem norm_stieltjesSubordination_derivative_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {z : ℂ} (hz : 0 < z.im) :
    let w := stieltjesSubordination μ hμ hτ z
    ‖(1-(τ:ℂ)*stieltjesInverseSquareIntegral μ w)⁻¹‖ ≤
      (z.im+τ*((τ⁻¹+μ.real univ)/2))/z.im := by
  intro w
  apply (norm_stieltjesSubordination_derivative_le_im_ratio μ hμ hτ hz).trans
  apply div_le_div_of_nonneg_right _ hz.le
  have h := norm_stieltjesSubordination_sub_le μ hμ hτ hz.le
  have hIm := Complex.im_le_norm (w-z)
  simp only [Complex.sub_im] at hIm
  change ‖w-z‖ ≤ τ*((τ⁻¹+μ.real univ)/2) at h
  linarith only [h,hIm]

end
end AggarwalHuang
