import AggarwalHuang.ClosingStripRegions
import AggarwalHuang.DysonRightCombinedCrossStripBound
import AggarwalHuang.DysonArcProductIntegrability

/-! # Genuine native L1 bounds for the close far-right part of a combined mixed cap -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

def dysonRightCrossStripBudget {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ) (GB : VerticalGraph) (L X : ℝ) : ℝ :=
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let D := gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial (fun i => -x i)) t (-a)
  ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*(∫ y : ℝ,‖GB.velocity y*Fb (GB.path y)‖)*
    polynomialCoeffNormSum D*(2+X)^D.natDegree*Real.exp (1/t)*Real.exp (-L^2/(8*t))

theorem dyson_right_cross_strip_native_integrable_bound {n : ℕ}
    (x : Fin n → ℝ) {t a b L A X : ℝ} (ht : 0 < t) (hab : b ≤ a) (hL : 0 ≤ L) (hX : 0 ≤ X)
    (ha : 2*|a| ≤ L) (hb : 2*|b| ≤ L) (hSource : ∀ i,|x i| ≤ A) (hA : A+1 ≤ L)
    (GA GB : VerticalGraph) {BA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hBB : ∀ y,|(GB.path y).re| ≤ BB)
    (hVB : AEStronglyMeasurable GB.velocity volume) (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (hGraphs : max (BA+1) (BB+1) ≤ L) (cR cL : ℝ)
    {l₁ u₁ l₂ u₂ : ℝ} (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂)
    (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂) :
    let S := rightClosingStrip L X cR cL
    let K := (S ×ˢ S).indicator (fun z : ℂ × ℂ => dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z.1 z.2)
    let F := ((Icc l₁ u₁) ×ˢ (Icc l₂ u₂)).indicator
      (fun p : ℝ × ℝ => U.velocity p.1*V.velocity p.2*K (U.path p.1,V.path p.2))
    let B := dysonRightCrossStripBudget x t a b GB L X
    Integrable F (volume.prod volume) ∧
      (∫ p,‖F p‖ ∂volume.prod volume) ≤ B*(∫ r in l₁..u₁,‖U.velocity r‖)*(∫ s in l₂..u₂,‖V.velocity s‖) ∧
      ‖V.integral (fun z => U.integral (fun w => K (w,z)))‖ ≤
        B*(∫ r in l₁..u₁,‖U.velocity r‖)*(∫ s in l₂..u₂,‖V.velocity s‖) := by
  intro S K F B
  have hMeas : Measurable K := (measurable_dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL).indicator
    ((measurableSet_rightClosingStrip L X cR cL).prod (measurableSet_rightClosingStrip L X cR cL))
  have hB : 0 ≤ B := by
    have hMass : 0 ≤ ∫ y : ℝ,‖GB.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (GB.path y)‖ :=
      integral_nonneg (fun _ => norm_nonneg _)
    have hCoeff := polynomialCoeffNormSum_nonneg (gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial (fun i => -x i)) t (-a))
    dsimp only [B,dysonRightCrossStripBudget]
    positivity
  have hPoint (z : ℂ × ℂ) : ‖K z‖ ≤ B := by
    dsimp only [K]
    by_cases hz : z ∈ S ×ˢ S
    · rw [Set.indicator_of_mem hz]
      exact norm_dyson_combined_cross_right_strip_le x ht hab hL ha hb hSource hA GA GB hBA hBB hVB hMB hGraphs
        cR cL z.1 z.2 hz.1.1 hz.2.1 hz.1.2.2.1 hz.2.2.2.1 hz.1.2.2.2.1 hz.2.2.2.2.1
        (rightClosingStrip_abs_re_le hL hz.1) (rightClosingStrip_abs_re_le hL hz.2) hz.1.2.2.2.2 hz.2.2.2.2.2
    · rw [Set.indicator_of_notMem hz,norm_zero]
      exact hB
  have hProduct := U.integrable_product_of_bounded_kernel h₁ h₂ V K hMeas hB (fun q _ r _ => hPoint _)
  exact ⟨hProduct.1,hProduct.2,U.norm_integral_integral_le_of_bounded_kernel h₁ h₂ V K hMeas hB (fun q _ r _ => hPoint _)⟩

end
end AggarwalHuang
