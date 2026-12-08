import AggarwalHuang.DysonExteriorCountSelfConnectorReduction
import AggarwalHuang.DysonGraphCountObservationDifference

/-! # The opposite-arm count difference retains its genuine constant Cauchy jump -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_exterior_count_observation_difference_eq_graph_difference_add_cut
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b c : ℝ) (G : VerticalGraph)
    {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    {z : ℂ} (hz : z.im ≠ 0) (hcz : z.re < c) (hSep : (G.path z.im).re ≠ z.re) :
    I*dysonVerticalCountKernel x t a c z-I*dysonVerticalCountKernel x t b c z=
      dysonGraphCountIntegrand x t a G z-dysonGraphCountIntegrand x t b G z+
        (if (G.path z.im).re < z.re then (2*Real.pi*I:ℂ)*(((b-a)/t:ℝ):ℂ) else 0) := by
  have hA := dysonGraphCountIntegrand_eq_extension_of_separated x ht a c G hB hVel hM hSep hcz
  have hB' := dysonGraphCountIntegrand_eq_extension_of_separated x ht b c G hB hVel hM hSep hcz
  have hSlit : ∀ i,z-(x i:ℂ) ∈ Complex.slitPlane := fun i => Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hz))
  have hLogA := deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht a z hSlit
  have hLogB := deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht b z hSlit
  have hDiff :
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a) z-
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b) z=(((b-a)/t:ℝ):ℂ) := by
    rw [hLogA,hLogB]
    push_cast
    ring
  unfold dysonGraphCountExtension dysonGraphCutLogDerivative at hA hB'
  by_cases hCut : (G.path z.im).re < z.re
  · rw [if_pos hCut] at hA hB' ⊢
    linear_combination -hA+hB'+(2*Real.pi*I:ℂ)*hDiff
  · rw [if_neg hCut] at hA hB' ⊢
    linear_combination -hA+hB'

theorem dyson_opposite_arm_exterior_count_divided_difference_eq_graph_difference_sub_jump
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b c : ℝ) (G : VerticalGraph)
    {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hcz : z.re < c) (hcw : w.re < c)
    (hLeft : z.re < (G.path z.im).re) (hRight : (G.path w.im).re < w.re) :
    dslope (fun p => I*dysonVerticalCountKernel x t a c p-I*dysonVerticalCountKernel x t b c p) z w=
      ((dysonGraphCountIntegrand x t a G z-dysonGraphCountIntegrand x t b G z)-
        (dysonGraphCountIntegrand x t a G w-dysonGraphCountIntegrand x t b G w)-
          (2*Real.pi*I:ℂ)*(((b-a)/t:ℝ):ℂ))/(z-w) := by
  have hNe : w ≠ z := by
    intro he
    rw [he] at hRight
    exact (not_lt_of_gt hLeft) hRight
  have hZ := dyson_exterior_count_observation_difference_eq_graph_difference_add_cut x ht a b c G
    hB hVel hM hz hcz (ne_of_gt hLeft)
  have hW := dyson_exterior_count_observation_difference_eq_graph_difference_add_cut x ht a b c G
    hB hVel hM hw hcw (ne_of_lt hRight)
  rw [dslope_of_ne _ hNe,slope_def_field]
  rw [if_neg (not_lt_of_ge hLeft.le),add_zero] at hZ
  rw [if_pos hRight] at hW
  rw [hZ,hW,show w-z=-(z-w) by ring,div_neg]
  ring

end
end AggarwalHuang
