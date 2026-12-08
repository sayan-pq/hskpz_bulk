import AggarwalHuang.GaussianGraphCauchyMeasurable
import AggarwalHuang.DysonWeightedVerticalAscentCap
import AggarwalHuang.DysonGraphProductObservationSymmetry

/-! # The true graph-product vertical ascent cap vanishes at every separated fixed outer point -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem tendsto_dysonGraphProduct_first_vertical_ascent_cap_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=offset+(q.val:ℂ))
    (z₂ : ℂ) (hOff₁ : (G₁.path z₂.im).re ≠ z₂.re) (hOff₂ : (G₂.path z₂.im).re ≠ z₂.re) :
    Tendsto (fun q => ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (fun z₁ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂)) atTop (𝓝 0) := by
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let J₁ := fun z₁ => ∫ y,G₁.velocity y*(Fa (G₁.path y)/((G₁.path y-z₁)*(G₁.path y-z₂)))
  let J₂ := fun z₁ => ∫ y,G₂.velocity y*(Fb (G₂.path y)/((G₂.path y-z₁)*(G₂.path y-z₂)))
  let H := fun z₁ => J₁ z₁*J₂ z₁/Fa z₂
  obtain ⟨C₁,hC₁,hBound₁⟩ := G₁.exists_gaussian_twoPole_exterior_compact_bound (R := ‖z₂‖)
    hB₁ hVel₁ hM₁ (dysonStartingPolynomial x) ht a
  obtain ⟨C₂,hC₂,hBound₂⟩ := G₂.exists_gaussian_twoPole_exterior_compact_bound (R := ‖z₂‖)
    hB₂ hVel₂ hM₂ (dysonStartingPolynomial x) ht b
  have hReal := tendsto_abs_re_shifted_ascent_atTop x ht b offset Z hUpper hPhase
  have hBound : ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ q in atTop,
      ∀ y ∈ Icc (0:ℝ) (Z q).im,‖H (verticalLinePoint (Z q).re y)‖ ≤ C := by
    refine ⟨C₁*C₂/‖Fa z₂‖,by positivity,?_⟩
    filter_upwards [hReal.eventually_ge_atTop
      (max (max (B₁+1) (‖z₂‖+1)) (max (B₂+1) (‖z₂‖+1)))] with q hExt
    intro y _
    have hExt₁ : max (B₁+1) (‖z₂‖+1) ≤ |(verticalLinePoint (Z q).re y).re| := by
      simpa only [verticalLinePoint_re] using (le_max_left _ _).trans hExt
    have hExt₂ : max (B₂+1) (‖z₂‖+1) ≤ |(verticalLinePoint (Z q).re y).re| := by
      simpa only [verticalLinePoint_re] using (le_max_right _ _).trans hExt
    have h₁ := hBound₁ (verticalLinePoint (Z q).re y) z₂ hExt₁ le_rfl hOff₁
    have h₂ := hBound₂ (verticalLinePoint (Z q).re y) z₂ hExt₂ le_rfl hOff₂
    change ‖J₁ (verticalLinePoint (Z q).re y)‖ ≤ C₁ at h₁
    change ‖J₂ (verticalLinePoint (Z q).re y)‖ ≤ C₂ at h₂
    dsimp only [H]
    rw [norm_div,norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul h₁ h₂ (norm_nonneg _) hC₁) (norm_nonneg _)
  have hLimit := tendsto_dyson_native_vertical_weighted_ascent_cap_zero x ht b A hSource
    offset Z hUpper hPhase (fun _ => H) hBound
  have hEq (z₁ : ℂ) : dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂=(Fb z₁)⁻¹*H z₁ := by
    dsimp only [dysonGraphTwoPoleOuterKernel,H,J₁,J₂,Fa,Fb]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simpa only [hEq] using hLimit

theorem tendsto_dysonGraphProduct_second_vertical_ascent_cap_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t a x (Z q)=offset+(q.val:ℂ))
    (z₁ : ℂ) (hOff₁ : (G₁.path z₁.im).re ≠ z₁.re) (hOff₂ : (G₂.path z₁.im).re ≠ z₁.re) :
    Tendsto (fun q => ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (fun z₂ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂)) atTop (𝓝 0) := by
  have h := tendsto_dysonGraphProduct_first_vertical_ascent_cap_zero x ht b a A hSource G₂ G₁
    hB₂ hVel₂ hM₂ hB₁ hVel₁ hM₁ offset Z hUpper hPhase z₁ hOff₂ hOff₁
  simpa only [dysonGraphTwoPoleOuterKernel_swap_observations] using h

end
end AggarwalHuang
