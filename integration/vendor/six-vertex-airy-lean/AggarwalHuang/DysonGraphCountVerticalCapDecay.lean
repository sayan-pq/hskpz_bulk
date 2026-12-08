import AggarwalHuang.DysonGraphCountVerticalCapBound
import AggarwalHuang.DysonPhaseAscentHeight

/-!
# Vanishing of the full-graph count contribution on actual vertical caps
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1200000

theorem tendsto_dyson_graph_count_vertical_caps_zero {α : Type*} {l : Filter α}
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (γ : VerticalGraph) {B M a₀ : ℝ} (hBound : ∀ y,|(γ.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable γ.velocity volume) (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M)
    (Z : α → ℂ) (hUpper : ∀ᶠ q in l,0 < (Z q).im)
    (hReal : Tendsto (fun q => |(Z q).re|) l atTop)
    (hHeight : Tendsto (fun q => (Z q).im) l (𝓝 0))
    (hPhaseLower : ∀ᶠ q in l,a₀ ≤ (finiteDysonPhase t E x (Z q)).re) :
    Tendsto (fun q => ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (dysonGraphCountIntegrand x t E γ)) l (𝓝 0) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let C := ∫ y : ℝ,‖γ.velocity y*deriv F (γ.path y)‖
  let D := Real.exp (-a₀)*C
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hLimit : Tendsto (fun q => (Z q).im*D) l (𝓝 0) := by
    simpa only [zero_mul] using hHeight.mul_const D
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
  filter_upwards [hUpper,hPhaseLower,hReal.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1),
    hReal.eventually_ge_atTop (B+1)] with q hq hPhase hFar hLarge
  have hSeparate : B < |(Z q).re| := by linarith only [hLarge]
  have hδ : 0 < |(Z q).re|-B := sub_pos.mpr hSeparate
  have hDen : 1 ≤ |(Z q).re|-B := by linarith only [hLarge]
  have hCap := norm_dyson_native_vertical_cap_graph_count_le x ht E (Z q).re A hSource hFar γ
    hBound hVel hVelocity hSeparate hq
  have hEnd : verticalLinePoint (Z q).re (Z q).im=Z q := Complex.re_add_im (Z q)
  rw [hEnd] at hCap
  have hExp : Real.exp (-(finiteDysonPhase t E x (Z q)).re) ≤ Real.exp (-a₀) :=
    Real.exp_le_exp.mpr (neg_le_neg hPhase)
  have hProduct := mul_le_mul_of_nonneg_left hDen hC
  have hRatio : C/(|(Z q).re|-B) ≤ C :=
    (div_le_iff₀ hδ).mpr (by simpa only [mul_one] using hProduct)
  have hCoefficient : Real.exp (-(finiteDysonPhase t E x (Z q)).re)*(C/(|(Z q).re|-B)) ≤ D :=
    mul_le_mul hExp hRatio (div_nonneg hC hδ.le) (Real.exp_nonneg _)
  calc
    _ ≤ Real.exp (-(finiteDysonPhase t E x (Z q)).re)*(C/(|(Z q).re|-B))*(Z q).im := hCap
    _ ≤ D*(Z q).im := mul_le_mul_of_nonneg_right hCoefficient hq.le
    _ = (Z q).im*D := mul_comm _ _

theorem tendsto_dyson_graph_count_vertical_caps_zero_of_phase_ends {α : Type*} {l : Filter α}
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (γ : VerticalGraph) {B M a₀ θ : ℝ} (hBound : ∀ y,|(γ.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable γ.velocity volume) (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M)
    (Z : α → ℂ) (hUpper : ∀ᶠ q in l,0 < (Z q).im)
    (hPhaseIm : ∀ᶠ q in l,(finiteDysonPhase t E x (Z q)).im=θ)
    (hPhaseLower : ∀ᶠ q in l,a₀ ≤ (finiteDysonPhase t E x (Z q)).re)
    (hReal : Tendsto (fun q => (Z q).re) l atTop ∨ Tendsto (fun q => (Z q).re) l atBot) :
    Tendsto (fun q => ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (dysonGraphCountIntegrand x t E γ)) l (𝓝 0) := by
  have hUpperNonneg := hUpper.mono fun _ h => h.le
  rcases hReal with hRight|hLeft
  · have hHeight := tendsto_im_zero_of_phase_im_fixed_and_re_atTop x ht E θ Z hUpperNonneg hPhaseIm hRight
    have hAbs : Tendsto (fun q => |(Z q).re|) l atTop := by
      apply tendsto_atTop.mpr
      intro C
      filter_upwards [hRight.eventually_ge_atTop C] with q hq
      exact hq.trans (le_abs_self _)
    exact tendsto_dyson_graph_count_vertical_caps_zero x ht E A hSource γ hBound hVel hVelocity
      Z hUpper hAbs hHeight hPhaseLower
  · have hHeight := tendsto_im_zero_of_phase_im_fixed_and_re_atBot x ht E θ Z hUpperNonneg hPhaseIm hLeft
    have hAbs : Tendsto (fun q => |(Z q).re|) l atTop := by
      apply tendsto_atTop.mpr
      intro C
      filter_upwards [(tendsto_atBot.mp hLeft) (-C)] with q hq
      exact (show C ≤ -(Z q).re by linarith only [hq]).trans (neg_le_abs _)
    exact tendsto_dyson_graph_count_vertical_caps_zero x ht E A hSource γ hBound hVel hVelocity
      Z hUpper hAbs hHeight hPhaseLower

end

end AggarwalHuang
