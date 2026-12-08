import AggarwalHuang.DysonFarVerticalStripGaussianBound

/-! # Exponential Gaussian inverse decay on the actual distant closing strips -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 2200000

theorem norm_inverse_gaussian_dyson_far_vertical_strip_le {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E U A y : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (hFarSource : A+1 ≤ |U|)
    (hFarE : 2*|E| ≤ |U|) (hFar : 4 ≤ |U|) (hy : |y| ≤ 1) :
    ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (verticalLinePoint U y))⁻¹‖ ≤
      Real.exp (-U^2/(16*t)) := by
  have hNode (i : Fin n) : 1 ≤ ‖verticalLinePoint U y-(x i:ℂ)‖ := by
    have hTri := abs_add_le (U-x i) (x i)
    rw [sub_add_cancel] at hTri
    have h : 1 ≤ |U-x i| := by linarith only [hTri,hFarSource,hSource i]
    exact h.trans (by simpa only [Complex.sub_re,verticalLinePoint_re,Complex.ofReal_re] using
      Complex.abs_re_le_norm (verticalLinePoint U y-(x i:ℂ)))
  have hProduct : 1 ≤ ∏ i : Fin n,‖verticalLinePoint U y-(x i:ℂ)‖ := by
    calc
      1 = ∏ _i : Fin n,(1:ℝ) := by simp
      _ ≤ ∏ i : Fin n,‖verticalLinePoint U y-(x i:ℂ)‖ :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => hNode i)
  have hEGap : |U|/2 ≤ |U-E| := by
    have h := abs_add_le (U-E) E
    rw [sub_add_cancel] at h
    linarith only [h,hFarE]
  have hESq := pow_le_pow_left₀ (div_nonneg (abs_nonneg U) (by norm_num : (0:ℝ)≤2)) hEGap 2
  have hUSq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hFar 2
  have hY : y^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
    simpa only [sq_abs,one_pow] using h
  have hQuad : U^2/8 ≤ (U-E)^2-y^2 := by
    simp only [div_pow,sq_abs] at hESq hUSq
    nlinarith only [hESq,hUSq,hY]
  have hRe : ((verticalLinePoint U y-(E:ℂ))^2/((2*t:ℝ):ℂ)).re=((U-E)^2-y^2)/(2*t) := by
    simp only [Complex.div_ofReal_re,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,
      verticalLinePoint_re,verticalLinePoint_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  have hExponent : U^2/(16*t) ≤ ((verticalLinePoint U y-(E:ℂ))^2/((2*t:ℝ):ℂ)).re := by
    rw [hRe]
    have h := div_le_div_of_nonneg_right hQuad (by positivity : 0 ≤ 2*t)
    exact (show U^2/(16*t)=(U^2/8)/(2*t) by ring).trans_le h
  have hNorm : Real.exp (U^2/(16*t)) ≤
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (verticalLinePoint U y)‖ := by
    unfold gaussianInverseHeatIntegrand dysonStartingPolynomial
    rw [Lagrange.eval_nodal,norm_mul,norm_prod,Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hExponent).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hProduct (Real.exp_nonneg _))
  rw [norm_inv]
  have h := (inv_le_inv₀ ((Real.exp_pos (U^2/(16*t))).trans_le hNorm)
    (Real.exp_pos (U^2/(16*t)))).mpr hNorm
  rw [←Real.exp_neg] at h
  exact h.trans_eq (by congr 1;ring)

end
end AggarwalHuang
