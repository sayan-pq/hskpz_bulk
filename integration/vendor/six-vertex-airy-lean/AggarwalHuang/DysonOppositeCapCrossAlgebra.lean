import AggarwalHuang.DysonFarLeftCapCrossAlgebra

/-! # Exact combined cross kernels at the two opposite real ends -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem norm_dyson_gaussian_observation_ratio_eq_exp {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) (z : ℂ) (hz : ∀ i,z ≠ (x i:ℂ)) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z‖=
      Real.exp (((a-b)/t)*(z.re-(a+b)/2)) := by
  have hRatio := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t b a hz hz
  rw [finiteDysonPhase_observation_sub x ht b a] at hRatio
  simp only [←div_eq_mul_inv] at hRatio
  rw [←hRatio,Complex.norm_exp]
  congr 1
  rw [←Complex.ofReal_div]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,zero_mul,sub_zero]
  ring

theorem dyson_combined_cross_opposite_caps_eq {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ)
    (z₁ z₂ : ℂ) (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hNe : z₁ ≠ z₂) (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR)
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) (forward : Bool)
    (hSides : if forward then
      z₁.re ≤ (GA.path z₁.im).re ∧ z₁.re ≤ (GB.path z₁.im).re ∧
      (GA.path z₂.im).re < z₂.re ∧ (GB.path z₂.im).re < z₂.re
      else (GA.path z₁.im).re < z₁.re ∧ (GB.path z₁.im).re < z₁.re ∧
      z₂.re ≤ (GA.path z₂.im).re ∧ z₂.re ≤ (GB.path z₂.im).re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let Ja := gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂
    let Jb := gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      if forward then
        -(2*Real.pi*I:ℂ)*(t:ℂ)^2/(z₁-z₂)*(Ja*(Fa z₂)⁻¹+Jb*(Fb z₁)⁻¹)
      else
        (2*Real.pi*I:ℂ)*(t:ℂ)^2/(z₁-z₂)*
          (Ja*(Fb z₂/Fa z₂)*(Fb z₁)⁻¹+Jb*(Fa z₁/Fb z₁)*(Fa z₂)⁻¹) := by
  intro Fa Fb Ja Jb
  unfold dysonCovarianceCombinedCrossOuterKernel
  rw [dysonCovarianceGraphResidueCrossOuterKernel_eq_left_cut_terms x GA GB t a b cL z₁ z₂
    hz₁ hz₂ hNe hL₁ hL₂,
    dysonCovarianceResidueGraphCrossOuterKernel_eq_right_cut_terms x GA GB t a b cR z₁ z₂
      hz₁ hz₂ hNe hR₁ hR₂]
  cases forward
  · simp only [Bool.false_eq_true,if_false] at hSides ⊢
    rcases hSides with ⟨hA₁,hB₁,hA₂,hB₂⟩
    simp only [if_pos hA₁,if_pos hB₁,if_neg (not_lt_of_ge hA₂),if_neg (not_lt_of_ge hB₂)]
    dsimp only [Fa,Fb,Ja,Jb]
    simp only [div_eq_mul_inv]
    ring
  · simp only [if_true] at hSides ⊢
    rcases hSides with ⟨hA₁,hB₁,hA₂,hB₂⟩
    simp only [if_neg (not_lt_of_ge hA₁),if_neg (not_lt_of_ge hB₁),if_pos hA₂,if_pos hB₂]
    dsimp only [Fa,Fb,Ja,Jb]
    simp only [div_eq_mul_inv]
    ring

end
end AggarwalHuang
