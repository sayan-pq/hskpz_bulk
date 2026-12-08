import AggarwalHuang.DysonFarStripGaussianDecay

/-! # Sharp Gaussian exponents before pairing the two observation colors -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1800000

theorem one_le_norm_dysonStartingPolynomial_of_real_gaps {n : ℕ}
    (x : Fin n → ℝ) (z : ℂ) (hGap : ∀ i,1 ≤ |z.re-x i|) :
    1 ≤ ‖(dysonStartingPolynomial x).eval z‖ := by
  have hNode (i : Fin n) : 1 ≤ ‖z-(x i:ℂ)‖ := (hGap i).trans
    (by simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (z-(x i:ℂ)))
  unfold dysonStartingPolynomial
  rw [Lagrange.eval_nodal,norm_prod]
  calc
    1 = ∏ _i : Fin n,(1:ℝ) := by simp
    _ ≤ ∏ i : Fin n,‖z-(x i:ℂ)‖ :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => hNode i)

theorem norm_inverse_gaussian_dyson_le_exp_neg_re_of_real_gaps {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (z : ℂ) (hGap : ∀ i,1 ≤ |z.re-x i|) :
    ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹‖ ≤
      Real.exp (-((z-(E:ℂ))^2/((2*t:ℝ):ℂ)).re) := by
  have hP := one_le_norm_dysonStartingPolynomial_of_real_gaps x z hGap
  have hNorm : Real.exp (((z-(E:ℂ))^2/((2*t:ℝ):ℂ)).re) ≤
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z‖ := by
    unfold gaussianInverseHeatIntegrand
    rw [norm_mul,Complex.norm_exp]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (Real.exp_nonneg _)
  rw [norm_inv]
  have h := (inv_le_inv₀ ((Real.exp_pos _).trans_le hNorm) (Real.exp_pos _)).mpr hNorm
  rwa [←Real.exp_neg] at h

theorem norm_inverse_gaussian_dyson_far_strip_sharp_le {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E U A y : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (hFarSource : A+1 ≤ |U|) (hy : |y| ≤ 1) :
    ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (verticalLinePoint U y))⁻¹‖ ≤
      Real.exp ((1-(U-E)^2)/(2*t)) := by
  have hGap (i : Fin n) : 1 ≤ |(verticalLinePoint U y).re-x i| := by
    rw [verticalLinePoint_re]
    have h := abs_add_le (U-x i) (x i)
    rw [sub_add_cancel] at h
    linarith only [h,hFarSource,hSource i]
  have h := norm_inverse_gaussian_dyson_le_exp_neg_re_of_real_gaps x t E (verticalLinePoint U y) hGap
  have hRe : ((verticalLinePoint U y-(E:ℂ))^2/((2*t:ℝ):ℂ)).re=((U-E)^2-y^2)/(2*t) := by
    simp only [Complex.div_ofReal_re,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,
      verticalLinePoint_re,verticalLinePoint_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  rw [hRe] at h
  have hY : y^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    simpa only [sq_abs,one_pow] using h
  apply h.trans (Real.exp_le_exp.mpr ?_)
  rw [←neg_div]
  exact div_le_div_of_nonneg_right (by linarith only [hY]) (by positivity)

end
end AggarwalHuang
