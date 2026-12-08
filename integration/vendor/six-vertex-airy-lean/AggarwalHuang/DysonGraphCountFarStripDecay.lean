import AggarwalHuang.DysonFarStripGaussianDecay
import AggarwalHuang.DysonGraphEndpointLogCapPoint

/-! # Genuine Gaussian decay of the graph count transform on closing strips -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem norm_dysonGraphCount_le_inverse_norm_mul_derivative_mass_div_gap {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph)
    {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    {z : ℂ} (hFar : B < |z.re|) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖dysonGraphCountIntegrand x t E G z‖ ≤
      ‖(F z)⁻¹‖*(∫ y : ℝ,‖G.velocity y*deriv F (G.path y)‖)/(|z.re|-B) := by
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
  exact (mul_le_mul_of_nonneg_left hInner (norm_nonneg _)).trans_eq (by ring)

theorem norm_dyson_graph_count_reflected_far_strip_le_gaussian {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E U A y : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (hFarSource : A+1 ≤ |U|)
    (hFarE : 2*|E| ≤ |U|) (hFar : 4 ≤ |U|) (hy : |y| ≤ 1)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ q,|(G.path q).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ q,‖G.velocity q‖ ≤ M)
    (hFarG : B < |U|) (e : Bool) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖dysonConjugateIf e I*dysonGraphCountIntegrand x t E G
      (dysonConjugateIf e (verticalLinePoint U y))‖ ≤
      (∫ q : ℝ,‖G.velocity q*deriv F (G.path q)‖)*Real.exp (-U^2/(16*t))/(|U|-B) := by
  intro F
  let z := dysonConjugateIf e (verticalLinePoint U y)
  have hRe : z.re=U := by
    cases e <;> simp only [z,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_re,verticalLinePoint_re]
  have hGaussian := norm_inverse_gaussian_dyson_far_vertical_strip_le x ht E U A y
    hSource hFarSource hFarE hFar hy
  have hInv : ‖(F z)⁻¹‖ ≤ Real.exp (-U^2/(16*t)) := by
    cases e
    · exact hGaussian
    · simpa only [F,z,dysonConjugateIf,if_true,gaussianInverseHeatIntegrand_dyson_conj,
        ←map_inv₀,Complex.norm_conj] using hGaussian
  have hPoint := norm_dysonGraphCount_le_inverse_norm_mul_derivative_mass_div_gap x ht E G hB hVel hM
    (by rw [hRe];exact hFarG)
  rw [hRe] at hPoint
  rw [norm_mul,norm_dysonConjugateIf,Complex.norm_I,one_mul]
  apply hPoint.trans
  have hC : 0 ≤ ∫ q : ℝ,‖G.velocity q*deriv F (G.path q)‖ := integral_nonneg (fun _ => norm_nonneg _)
  have h := mul_le_mul_of_nonneg_right hInv hC
  exact (div_le_div_of_nonneg_right h (sub_nonneg.mpr hFarG.le)).trans_eq (by ring)

end
end AggarwalHuang
