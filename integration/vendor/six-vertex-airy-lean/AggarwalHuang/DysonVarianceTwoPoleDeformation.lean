import AggarwalHuang.VerticalGraphSimplePoleCrossing

/-!
# Actual two-pole Gaussian deformation for the covariance cycle

Both exterior vertical directions are covered. The residual is the
explicit difference of the graph cut and the original vertical cut.
All one-dimensional Gaussian integrability is proved internally.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 700000

def gaussianVerticalGraphPoleResidue (G : VerticalGraph) (p : Polynomial ℂ)
    (t E c : ℝ) (z : ℂ) : ℂ :=
  (2*Real.pi*I:ℂ)*gaussianInverseHeatIntegrand p t E z*
    ((if (G.path z.im).re < z.re then 1 else 0)-(if c < z.re then 1 else 0))

theorem integral_gaussian_verticalGraph_simplePole_sub_eq_any_vertical
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E c : ℝ) (z : ℂ)
    (hz : (G.path z.im).re ≠ z.re) (hc : c ≠ z.re) :
    I*(∫ y,gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/(verticalLinePoint c y-z))-
      (∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z)))=
      gaussianVerticalGraphPoleResidue G p t E c z := by
  let C := max c z.re+1
  have hzC : z.re < C := by dsimp only [C];linarith [le_max_right c z.re]
  have hGraph := integral_gaussian_verticalGraph_simplePole_sub_eq G hB hVel hM p ht E C z hz hzC
  let V := VerticalGraph.vertical c
  have hVB (y : ℝ) : |(V.path y).re| ≤ |c| := by simp [V,VerticalGraph.vertical]
  have hVV : AEStronglyMeasurable V.velocity volume := aestronglyMeasurable_const
  have hVM (y : ℝ) : ‖V.velocity y‖ ≤ 1 := by simp [V,VerticalGraph.vertical]
  have hVZ : (V.path z.im).re ≠ z.re := by simpa only [V,VerticalGraph.vertical,verticalLinePoint_re] using hc
  have hVertical := integral_gaussian_verticalGraph_simplePole_sub_eq V hVB hVV hVM p ht E C z hVZ hzC
  simp only [V,VerticalGraph.vertical,verticalLinePoint_re,integral_const_mul] at hVertical
  unfold gaussianVerticalGraphPoleResidue
  by_cases hG : (G.path z.im).re < z.re <;> by_cases hC : c < z.re <;>
    simp only [hG,hC,if_true,if_false] at hGraph hVertical ⊢ <;>
    linear_combination hGraph-hVertical

theorem gaussian_twoPole_partial_fraction {w z₁ z₂ F : ℂ}
    (h₁ : w ≠ z₁) (h₂ : w ≠ z₂) (h₁₂ : z₁ ≠ z₂) :
    F/((w-z₁)*(w-z₂))=(F/(w-z₁)-F/(w-z₂))/(z₁-z₂) := by
  field_simp [sub_ne_zero.mpr h₁,sub_ne_zero.mpr h₂,sub_ne_zero.mpr h₁₂]
  ring

theorem integrable_gaussian_vertical_twoPole (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) (z₁ z₂ : ℂ) (hc₁ : c ≠ z₁.re) (hc₂ : c ≠ z₂.re) (h₁₂ : z₁ ≠ z₂) :
    Integrable (fun y => gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/
      ((verticalLinePoint c y-z₁)*(verticalLinePoint c y-z₂))) := by
  have hI₁ := integrable_gaussianInverseHeatIntegrand_div_vertical p ht E c z₁ hc₁ 1
  have hI₂ := integrable_gaussianInverseHeatIntegrand_div_vertical p ht E c z₂ hc₂ 1
  simp only [pow_one] at hI₁ hI₂
  apply ((hI₁.sub hI₂).div_const (z₁-z₂)).congr
  apply ae_of_all
  intro y
  symm
  apply gaussian_twoPole_partial_fraction _ _ h₁₂
  · intro he
    exact hc₁ (by simpa only [verticalLinePoint_re] using congrArg Complex.re he)
  · intro he
    exact hc₂ (by simpa only [verticalLinePoint_re] using congrArg Complex.re he)

theorem VerticalGraph.integrable_gaussian_twoPole (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (z₁ z₂ : ℂ) (hz₁ : (G.path z₁.im).re ≠ z₁.re) (hz₂ : (G.path z₂.im).re ≠ z₂.re)
    (h₁₂ : z₁ ≠ z₂) :
    Integrable (fun y => G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/
      ((G.path y-z₁)*(G.path y-z₂)))) := by
  have hI₁ := G.integrable_gaussian_div_pole hB hVel hM p ht E z₁ hz₁ 1
  have hI₂ := G.integrable_gaussian_div_pole hB hVel hM p ht E z₂ hz₂ 1
  simp only [pow_one] at hI₁ hI₂
  apply ((hI₁.sub hI₂).div_const (z₁-z₂)).congr
  apply ae_of_all
  intro y
  change (G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₁))-
      G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z₂)))/(z₁-z₂)=
    G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/((G.path y-z₁)*(G.path y-z₂)))
  rw [gaussian_twoPole_partial_fraction (G.path_ne hz₁ y) (G.path_ne hz₂ y) h₁₂]
  ring

theorem integral_gaussian_verticalGraph_twoPole_sub_eq (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : (G.path z₁.im).re ≠ z₁.re) (hz₂ : (G.path z₂.im).re ≠ z₂.re)
    (hc₁ : c ≠ z₁.re) (hc₂ : c ≠ z₂.re) (h₁₂ : z₁ ≠ z₂) :
    let F := gaussianInverseHeatIntegrand p t E
    I*(∫ y,F (verticalLinePoint c y)/((verticalLinePoint c y-z₁)*(verticalLinePoint c y-z₂)))-
      (∫ y,G.velocity y*(F (G.path y)/((G.path y-z₁)*(G.path y-z₂))))=
      (gaussianVerticalGraphPoleResidue G p t E c z₁-
        gaussianVerticalGraphPoleResidue G p t E c z₂)/(z₁-z₂) := by
  intro F
  have hV₁ : Integrable (fun y => F (verticalLinePoint c y)/(verticalLinePoint c y-z₁)) := by
    simpa only [pow_one,F,verticalLinePoint] using integrable_gaussianInverseHeatIntegrand_div_vertical p ht E c z₁ hc₁ 1
  have hV₂ : Integrable (fun y => F (verticalLinePoint c y)/(verticalLinePoint c y-z₂)) := by
    simpa only [pow_one,F,verticalLinePoint] using integrable_gaussianInverseHeatIntegrand_div_vertical p ht E c z₂ hc₂ 1
  have hG₁ : Integrable (fun y => G.velocity y*(F (G.path y)/(G.path y-z₁))) := by
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hVel hM p ht E z₁ hz₁ 1
  have hG₂ : Integrable (fun y => G.velocity y*(F (G.path y)/(G.path y-z₂))) := by
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hVel hM p ht E z₂ hz₂ 1
  have hV : (∫ y,F (verticalLinePoint c y)/((verticalLinePoint c y-z₁)*(verticalLinePoint c y-z₂)))=
      ((∫ y,F (verticalLinePoint c y)/(verticalLinePoint c y-z₁))-
        (∫ y,F (verticalLinePoint c y)/(verticalLinePoint c y-z₂)))/(z₁-z₂) := by
    rw [←integral_sub hV₁ hV₂,←integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    apply gaussian_twoPole_partial_fraction _ _ h₁₂
    · intro he
      exact hc₁ (by simpa only [verticalLinePoint_re] using congrArg Complex.re he)
    · intro he
      exact hc₂ (by simpa only [verticalLinePoint_re] using congrArg Complex.re he)
  have hG : (∫ y,G.velocity y*(F (G.path y)/((G.path y-z₁)*(G.path y-z₂))))=
      ((∫ y,G.velocity y*(F (G.path y)/(G.path y-z₁)))-
        (∫ y,G.velocity y*(F (G.path y)/(G.path y-z₂))))/(z₁-z₂) := by
    rw [←integral_sub hG₁ hG₂,←integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change G.velocity y*(F (G.path y)/((G.path y-z₁)*(G.path y-z₂)))=
        (G.velocity y*(F (G.path y)/(G.path y-z₁))-G.velocity y*(F (G.path y)/(G.path y-z₂)))/(z₁-z₂)
      rw [gaussian_twoPole_partial_fraction (G.path_ne hz₁ y) (G.path_ne hz₂ y) h₁₂]
      ring
  have h₁ := integral_gaussian_verticalGraph_simplePole_sub_eq_any_vertical G hB hVel hM p ht E c z₁ hz₁ hc₁
  have h₂ := integral_gaussian_verticalGraph_simplePole_sub_eq_any_vertical G hB hVel hM p ht E c z₂ hz₂ hc₂
  rw [hV,hG]
  linear_combination (h₁-h₂)/(z₁-z₂)

end
end AggarwalHuang
