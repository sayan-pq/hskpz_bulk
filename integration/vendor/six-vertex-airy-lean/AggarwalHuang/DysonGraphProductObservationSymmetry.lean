import AggarwalHuang.DysonPositiveRadialGraphProductBound

/-! # Exact observation exchange for the normalized graph product -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem dysonGraphTwoPoleOuterKernel_swap_observations {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (G₁ G₂ : VerticalGraph) (z₁ z₂ : ℂ) :
    dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂=
      dysonGraphTwoPoleOuterKernel x t b a G₂ G₁ z₂ z₁ := by
  have hSwap (G : VerticalGraph) (E : ℝ) :
      (fun y => G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (G.path y)/
        ((G.path y-z₁)*(G.path y-z₂))))=
      (fun y => G.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (G.path y)/
        ((G.path y-z₂)*(G.path y-z₁)))) := by
    funext y
    rw [mul_comm (G.path y-z₁) (G.path y-z₂)]
  unfold dysonGraphTwoPoleOuterKernel
  rw [hSwap G₁ a,hSwap G₂ b]
  ring

theorem dysonRadialGraphProduct_swap_observations {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (G₁ G₂ : VerticalGraph) (S₁ S₂ : ℝ → ℂ)
    (f₁ f₂ : Bool) (p : ℝ×ℝ) :
    dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) p=
      dysonPositiveRadialProductKernel S₂ S₁ f₂ f₁ (dysonGraphTwoPoleOuterKernel x t b a G₂ G₁) p.swap := by
  unfold dysonPositiveRadialProductKernel
  dsimp only [Prod.swap]
  rw [dysonGraphTwoPoleOuterKernel_swap_observations]
  ring

theorem integral_norm_dysonRadialGraphProduct_swap_observations {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (G₁ G₂ : VerticalGraph) (S₁ S₂ : ℝ → ℂ) (f₁ f₂ : Bool) :
    (∫ p,‖dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) p‖
      ∂volume.prod volume)=
      ∫ p,‖dysonPositiveRadialProductKernel S₂ S₁ f₂ f₁ (dysonGraphTwoPoleOuterKernel x t b a G₂ G₁) p‖
        ∂volume.prod volume := by
  rw [←integral_prod_swap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => congrArg norm
    (dysonRadialGraphProduct_swap_observations x t a b G₁ G₂ S₁ S₂ f₁ f₂ p.swap))

end
end AggarwalHuang
