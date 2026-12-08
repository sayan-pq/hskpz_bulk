import AggarwalHuang.DysonGraphResidueJumpKernel

/-! # The signed original graph–residue point factor has the exact local decomposition -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

def dysonOriginalGraphResiduePointKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b cL : ℝ) (w z₁ z₂ : ℂ) : ℂ :=
  (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹*
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/((w-z₁)*(w-z₂)))*
      gaussianTwoPoleResidueDifference G (dysonStartingPolynomial x) t b cL z₁ z₂

theorem original_graph_residue_point_eq_analytic_add_jump {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b cL : ℝ) (w z₁ z₂ : ℂ)
    (h₁₂ : z₁ ≠ z₂) (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    dysonOriginalGraphResiduePointKernel x G t a b cL w z₁ z₂=
      (2*Real.pi*I:ℂ)*(dysonGraphResidueAnalyticPointKernel x G t a b w z₁ z₂+
        dysonGraphResidueJumpPointKernel x G t a b w z₁ z₂) := by
  by_cases hW₁ : w=z₁
  · subst w
    simp only [dysonOriginalGraphResiduePointKernel,dysonGraphResidueAnalyticPointKernel,
      dysonGraphResidueJumpPointKernel,sub_self,zero_mul,div_zero,mul_zero,add_zero]
  by_cases hW₂ : w=z₂
  · subst w
    simp only [dysonOriginalGraphResiduePointKernel,dysonGraphResidueAnalyticPointKernel,
      dysonGraphResidueJumpPointKernel,sub_self,mul_zero,div_zero,zero_mul,add_zero]
  exact normalized_gaussian_graph_residue_point_eq_analytic_add_jump x G t a b cL w z₁ z₂
    h₁₂ hW₁ hW₂ hz₁ hz₂ hL₁ hL₂

def dysonSignedOriginalGraphResiduePointKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b cL : ℝ) (w z₁ z₂ : ℂ) (e f₁ f₂ : Bool) : ℂ :=
  dysonOriginalGraphResiduePointKernel x G t a b cL
    (dysonConjugateIf e w) (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₂ z₂)

theorem signed_original_graph_residue_point_eq_analytic_add_jump {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b cL : ℝ) (w z₁ z₂ : ℂ)
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (e f₁ f₂ : Bool) (h₁₂ : dysonConjugateIf f₁ z₁ ≠ dysonConjugateIf f₂ z₂) :
    dysonSignedOriginalGraphResiduePointKernel x G t a b cL w z₁ z₂ e f₁ f₂=
      (2*Real.pi*I:ℂ)*(dysonSignedGraphResidueAnalyticPointKernel x G t a b w z₁ z₂ e f₁ f₂+
        dysonSignedGraphResidueJumpPointKernel x G t a b w z₁ z₂ e f₁ f₂) := by
  have hRe (f : Bool) (z : ℂ) : (dysonConjugateIf f z).re=z.re := by
    cases f <;> simp [dysonConjugateIf]
  exact original_graph_residue_point_eq_analytic_add_jump x G t a b cL _ _ _ h₁₂
    (fun i => dysonConjugateIf_ne_real_of_upper hz₁ f₁ (x i))
    (fun i => dysonConjugateIf_ne_real_of_upper hz₂ f₂ (x i))
    (by rw [hRe];exact hL₁) (by rw [hRe];exact hL₂)

end
end AggarwalHuang
