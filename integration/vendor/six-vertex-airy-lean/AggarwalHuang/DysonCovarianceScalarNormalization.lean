import AggarwalHuang.DysonCappedCovarianceThreeTerms
import AggarwalHuang.DysonCappedResidueNormalization

/-! # The original covariance coefficient cancels both genuine time normalizations -/
namespace AggarwalHuang
open Complex
noncomputable section

def dysonCovarianceOuterPrefactor (t : ℝ) : ℂ :=
  ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)

theorem dysonCovarianceOuterPrefactor_mul_time_sq {t : ℝ} (ht : 0 < t) :
    dysonCovarianceOuterPrefactor t*(t:ℂ)^2= -((16:ℂ)*(Real.pi:ℂ)^4)⁻¹ := by
  have htc : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold dysonCovarianceOuterPrefactor
  push_cast
  field_simp [htc,hπ,Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

theorem dysonCovarianceOuterPrefactor_mul_residue_normalization {t : ℝ} (ht : 0 < t) :
    dysonCovarianceOuterPrefactor t*((2*Real.pi*I:ℂ)^2*(t:ℂ)^2)=((4:ℂ)*(Real.pi:ℂ)^2)⁻¹ := by
  calc
    _ = (dysonCovarianceOuterPrefactor t*(t:ℂ)^2)*(2*Real.pi*I:ℂ)^2 := by ring
    _ = _ := by
      rw [dysonCovarianceOuterPrefactor_mul_time_sq ht]
      have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hπ]
      ring_nf
      simp only [Complex.I_sq]
      norm_num

theorem norm_dysonCovarianceOuterPrefactor_mul_time_sq_le_one {t : ℝ} (ht : 0 < t) :
    ‖dysonCovarianceOuterPrefactor t*(t:ℂ)^2‖ ≤ 1 := by
  rw [dysonCovarianceOuterPrefactor_mul_time_sq ht]
  simp only [norm_neg,norm_inv,norm_mul,norm_ofNat,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hPow : 1 ≤ Real.pi^4 := one_le_pow₀ (by linarith only [Real.pi_gt_three])
  exact (inv_le_one₀ (by positivity)).mpr (by nlinarith only [hPow])

theorem norm_dysonCovarianceOuterPrefactor_mul_residue_normalization_le_one {t : ℝ} (ht : 0 < t) :
    ‖dysonCovarianceOuterPrefactor t*((2*Real.pi*I:ℂ)^2*(t:ℂ)^2)‖ ≤ 1 := by
  rw [dysonCovarianceOuterPrefactor_mul_residue_normalization ht]
  simp only [norm_inv,norm_mul,norm_ofNat,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hPow : 1 ≤ Real.pi^2 := one_le_pow₀ (by linarith only [Real.pi_gt_three])
  exact (inv_le_one₀ (by positivity)).mpr (by nlinarith only [hPow])

theorem DysonCappedCombinedCovarianceData.graph_product_integral_eq_time_sq {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa) :
    C.first.integral (fun z => C.second.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))=
      (t:ℂ)^2*C.first.integral (fun z => C.second.integral (dysonGraphTwoPoleOuterKernel x t a b GA GB z)) := by
  have hFun : dysonCovarianceGraphGraphOuterKernel x GA GB t a b=
      fun z w => (t:ℂ)^2*dysonGraphTwoPoleOuterKernel x t a b GA GB z w := by
    funext z w
    exact dysonCovarianceGraphGraphOuterKernel_eq_time_sq_graph_product x GA GB t a b z w
  rw [hFun]
  simp only [DysonEnclosingContour.integral_const_mul]

theorem DysonCappedCombinedCovarianceData.scaled_graph_product_integral_bound {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T B : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (ht : 0 < t)
    (hB : ‖C.first.integral (fun z => C.second.integral (dysonGraphTwoPoleOuterKernel x t a b GA GB z))‖ ≤ B) :
    ‖dysonCovarianceOuterPrefactor t*C.first.integral (fun z => C.second.integral
      (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))‖ ≤ B := by
  rw [C.graph_product_integral_eq_time_sq,←mul_assoc,norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_dysonCovarianceOuterPrefactor_mul_time_sq_le_one ht)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hB)

theorem DysonCappedCombinedCovarianceData.scaled_residue_integral_bound {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T B : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (ht : 0 < t)
    (hB : ‖C.first.integral (fun z => C.second.integral
      (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))‖ ≤ B) :
    ‖dysonCovarianceOuterPrefactor t*C.first.integral (fun z => C.second.integral
      (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))‖ ≤ B := by
  rw [C.original_residue_integral_eq_normalized,←mul_assoc,norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_dysonCovarianceOuterPrefactor_mul_residue_normalization_le_one ht)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hB)

end
end AggarwalHuang
