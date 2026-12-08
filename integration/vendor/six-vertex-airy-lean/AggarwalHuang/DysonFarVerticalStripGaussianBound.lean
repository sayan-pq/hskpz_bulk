import AggarwalHuang.DysonGraphCountVerticalCapBound
import AggarwalHuang.ReflectedEndpointComplexLogBound

/-! # Every Gaussian observation is bounded below on a sufficiently distant thin vertical strip -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1800000

theorem one_le_norm_gaussian_dyson_far_vertical_strip {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E U A y : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (hFarSource : A+1 ≤ |U|)
    (hFarE : |E|+1 ≤ |U|) (hy : |y| ≤ 1) :
    1 ≤ ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (verticalLinePoint U y)‖ := by
  have hGap (a : ℝ) (ha : |a|+1 ≤ |U|) : 1 ≤ |U-a| := by
    have h := abs_add_le (U-a) a
    rw [sub_add_cancel] at h
    linarith only [h,ha]
  have hNode (i : Fin n) : 1 ≤ ‖verticalLinePoint U y-(x i:ℂ)‖ := by
    have h := hGap (x i) (by linarith only [hFarSource,hSource i])
    exact h.trans (by simpa only [Complex.sub_re,verticalLinePoint_re,Complex.ofReal_re] using
      Complex.abs_re_le_norm (verticalLinePoint U y-(x i:ℂ)))
  have hProduct : 1 ≤ ∏ i : Fin n,‖verticalLinePoint U y-(x i:ℂ)‖ := by
    calc
      1 = ∏ _i : Fin n,(1:ℝ) := by simp
      _ ≤ ∏ i : Fin n,‖verticalLinePoint U y-(x i:ℂ)‖ :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => hNode i)
  have hEGap := hGap E hFarE
  have hY : y^2 ≤ 1 := by nlinarith only [sq_abs y,(sq_le_sq₀ (abs_nonneg y) (by norm_num : (0:ℝ)≤1)).mpr hy]
  have hE2 : 1 ≤ (U-E)^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hEGap 2
    simpa only [one_pow,sq_abs] using h
  have hRe : ((verticalLinePoint U y-(E:ℂ))^2/((2*t:ℝ):ℂ)).re=((U-E)^2-y^2)/(2*t) := by
    simp only [Complex.div_ofReal_re,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,
      verticalLinePoint_re,verticalLinePoint_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  have hExp : 1 ≤ Real.exp (((verticalLinePoint U y-(E:ℂ))^2/((2*t:ℝ):ℂ)).re) := by
    apply Real.one_le_exp_iff.mpr
    rw [hRe]
    exact div_nonneg (by linarith only [hE2,hY]) (by positivity)
  unfold gaussianInverseHeatIntegrand dysonStartingPolynomial
  rw [Lagrange.eval_nodal,norm_mul,norm_prod,Complex.norm_exp]
  nlinarith only [hProduct,hExp,mul_nonneg (sub_nonneg.mpr hProduct) (sub_nonneg.mpr hExp)]

theorem norm_complex_log_reflected_vertical_sub_le (U y : ℝ) (z₀ : ℂ)
    (hy : |y| ≤ 1) (hFar : ‖z₀‖+1 ≤ |U|) (e f : Bool) :
    ‖Complex.log (dysonConjugateIf e (verticalLinePoint U y)-dysonConjugateIf f z₀)‖ ≤
      |U|+1+‖z₀‖+Real.pi := by
  have hRe (b : Bool) (z : ℂ) : (dysonConjugateIf b z).re=z.re := by cases b <;> simp [dysonConjugateIf]
  have hDist : 1 ≤ ‖dysonConjugateIf e (verticalLinePoint U y)-dysonConjugateIf f z₀‖ := by
    have hTri := abs_add_le (U-z₀.re) z₀.re
    rw [sub_add_cancel] at hTri
    have hLower : 1 ≤ |U-z₀.re| := by linarith only [hTri,hFar,Complex.abs_re_le_norm z₀]
    exact hLower.trans (by simpa only [Complex.sub_re,hRe,verticalLinePoint_re] using
      Complex.abs_re_le_norm (dysonConjugateIf e (verticalLinePoint U y)-dysonConjugateIf f z₀))
  have hNorm : ‖dysonConjugateIf e (verticalLinePoint U y)-dysonConjugateIf f z₀‖ ≤ |U|+1+‖z₀‖ := by
    have hCap : ‖verticalLinePoint U y‖ ≤ |U|+1 := by
      have h := Complex.norm_le_abs_re_add_abs_im (verticalLinePoint U y)
      rw [verticalLinePoint_re,verticalLinePoint_im] at h
      linarith only [h,hy]
    exact (norm_sub_le _ _).trans (by simpa only [norm_dysonConjugateIf] using add_le_add_left hCap ‖z₀‖)
  have hLog : |Real.log ‖dysonConjugateIf e (verticalLinePoint U y)-dysonConjugateIf f z₀‖| ≤
      |U|+1+‖z₀‖ := by
    rw [abs_of_nonneg (Real.log_nonneg hDist)]
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hDist)).trans (by linarith only [hNorm])
  exact (norm_complex_log_le_abs_real_log_norm_add_pi _).trans (add_le_add_left hLog _)

end
end AggarwalHuang
