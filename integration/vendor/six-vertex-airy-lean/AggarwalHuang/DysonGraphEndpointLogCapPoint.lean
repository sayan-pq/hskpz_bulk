import AggarwalHuang.DysonFarVerticalStripGaussianBound

/-! # Uniform actual graph-transform endpoint-log bounds on the remote thin caps -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem norm_dysonGraphCount_le_derivative_mass_div_real_gap {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph)
    {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    {z : ℂ} (hFar : B < |z.re|)
    (hInv : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹‖ ≤ 1) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖dysonGraphCountIntegrand x t E G z‖ ≤
      (∫ y : ℝ,‖G.velocity y*deriv F (G.path y)‖)/(|z.re|-B) := by
  intro F
  let J := fun y => G.velocity y*deriv F (G.path y)
  have hJI : Integrable J := integrable_verticalGraph_deriv_gaussianInverseHeat
    (dysonStartingPolynomial x) ht E G hB hVel hM
  have hGap (y : ℝ) : |z.re|-B ≤ ‖G.path y-z‖ := by
    have h := abs_add_le (z.re-(G.path y).re) (G.path y).re
    rw [sub_add_cancel] at h
    have hAbs : |z.re|-B ≤ |z.re-(G.path y).re| := by linarith only [h,hB y]
    exact hAbs.trans (by simpa only [Complex.sub_re,abs_sub_comm] using Complex.abs_re_le_norm (G.path y-z))
  have hInner := (integrable_and_norm_integral_curvePole_le hJI G.continuous_path (sub_pos.mpr hFar) hGap).2
  have hEq (y : ℝ) : G.velocity y*(deriv F (G.path y)/(G.path y-z))=J y/(G.path y-z) := by
    dsimp only [J]
    ring
  change ‖(F z)⁻¹*(∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-z)))‖ ≤ _
  simp_rw [hEq]
  rw [norm_mul]
  have h := mul_le_mul hInv hInner (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  simpa only [one_mul] using h

theorem norm_dyson_graph_endpointLog_reflected_cap_le_three_mass {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E U A y : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (hFarSource : A+1 ≤ |U|) (hFarE : |E|+1 ≤ |U|)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ q,|(G.path q).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ q,‖G.velocity q‖ ≤ M)
    (z₀ : ℂ) (hFar : 2*(B+1+‖z₀‖+Real.pi) ≤ |U|) (hy : |y| ≤ 1) (e f : Bool) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖dysonConjugateIf e I*dysonGraphCountIntegrand x t E G (dysonConjugateIf e (verticalLinePoint U y))*
      Complex.log (dysonConjugateIf e (verticalLinePoint U y)-dysonConjugateIf f z₀)‖ ≤
        3*(∫ q : ℝ,‖G.velocity q*deriv F (G.path q)‖) := by
  intro F
  let C := ∫ q : ℝ,‖G.velocity q*deriv F (G.path q)‖
  let d := |U|-B
  let N := |U|+1+‖z₀‖+Real.pi
  have hC0 : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hd : 0 < d := by dsimp only [d];linarith only [hFar,hB0,norm_nonneg z₀,Real.pi_pos]
  have hFarZ : ‖z₀‖+1 ≤ |U| := by linarith only [hFar,hB0,norm_nonneg z₀,Real.pi_pos]
  have hLog := norm_complex_log_reflected_vertical_sub_le U y z₀ hy hFarZ e f
  have hGaussian := one_le_norm_gaussian_dyson_far_vertical_strip x ht E U A y hSource hFarSource hFarE hy
  have hGaussianRef : 1 ≤ ‖F (dysonConjugateIf e (verticalLinePoint U y))‖ := by
    cases e
    · exact hGaussian
    · simpa only [F,dysonConjugateIf,if_true,gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj] using hGaussian
  have hRe : (dysonConjugateIf e (verticalLinePoint U y)).re=U := by
    cases e <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re,verticalLinePoint_re]
  have hH := norm_dysonGraphCount_le_derivative_mass_div_real_gap x ht E G hB hVel hM
    (by rw [hRe];exact sub_pos.mp hd)
    (by rw [norm_inv];exact inv_le_one_of_one_le₀ hGaussianRef)
  rw [hRe] at hH
  change ‖dysonGraphCountIntegrand x t E G (dysonConjugateIf e (verticalLinePoint U y))‖ ≤ C/d at hH
  rw [norm_mul,norm_mul,norm_dysonConjugateIf,Complex.norm_I,one_mul]
  have h := mul_le_mul hH hLog (norm_nonneg _) (div_nonneg hC0 hd.le)
  apply h.trans
  change (C/d)*N ≤ 3*C
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hN : N ≤ 3*d := by
    dsimp only [N,d]
    linarith only [hFar,hB0,norm_nonneg z₀,Real.pi_pos]
  have hScaled := mul_le_mul_of_nonneg_left hN hC0
  convert hScaled using 1
  ring

end
end AggarwalHuang
