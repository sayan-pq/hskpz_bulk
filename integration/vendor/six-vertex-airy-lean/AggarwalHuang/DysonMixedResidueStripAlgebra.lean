import AggarwalHuang.DysonFullResidueReflectedCore

/-! # Only one Gaussian ratio remains on a mixed small/far residue strip -/

namespace AggarwalHuang
open Complex
noncomputable section

theorem residue_far_first_algebra (P : Prop) [Decidable P] (A B E X Y D : ℂ)
    (hAB : A*B=E) :
    ((A*(if P then 1 else 0)-X)*(((if P then 1 else 0)-1)-B*(Y-1)))/D^2=
      (E*(if P then 1 else 0)*(1-Y)+X*(1-(if P then 1 else 0))-B*X*(1-Y))/D^2 := by
  rw [←hAB]
  by_cases h : P <;> simp only [h,if_true,if_false] <;> ring

theorem residue_far_second_algebra (P : Prop) [Decidable P] (A B E X Y D : ℂ)
    (hAB : A*B=E) :
    ((A*X-(if P then 1 else 0))*((Y-1)-B*((if P then 1 else 0)-1)))/D^2=
      (-A*X*(1-Y)+E*X*(1-(if P then 1 else 0))+(if P then 1 else 0)*(1-Y))/D^2 := by
  rw [←hAB]
  by_cases h : P <;> simp only [h,if_true,if_false] <;> ring

theorem dyson_normalized_residue_kernel_exterior_eq {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    dysonNormalizedFullResidueKernel x GA GB t a b cR cL z₁ z₂=
      ((Fa z₁/Fa z₂*verticalGraphCutValue GA z₁-verticalGraphCutValue GA z₂)*
        ((verticalGraphCutValue GB z₁-1)-(Fb z₂/Fb z₁)*(verticalGraphCutValue GB z₂-1)))/(z₁-z₂)^2 := by
  intro Fa Fb
  simp only [Fa,Fb,dysonNormalizedFullResidueKernel,verticalGraphCutOffset,
    if_neg hR₁.asymm,if_neg hR₂.asymm,if_pos hL₁,if_pos hL₂,sub_zero]

theorem dyson_normalized_residue_far_first_eq {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (hNodes₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hNodes₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (P : Prop) [Decidable P]
    (hGa : (GA.path z₁.im).re < z₁.re ↔ P) (hGb : (GB.path z₁.im).re < z₁.re ↔ P) :
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let E := Complex.exp ((((b-a)/t:ℝ):ℂ)*(z₁-z₂))
    let X := verticalGraphCutValue GA z₂
    let Y := verticalGraphCutValue GB z₂
    dysonNormalizedFullResidueKernel x GA GB t a b cR cL z₁ z₂=
      (E*(if P then 1 else 0)*(1-Y)+X*(1-(if P then 1 else 0))-
        (Fb z₂/Fb z₁)*X*(1-Y))/(z₁-z₂)^2 := by
  intro Fb E X Y
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  have hAB : (Fa z₁/Fa z₂)*(Fb z₂/Fb z₁)=E := by
    have h := dyson_gaussian_cross_observation_ratio x ht a b z₁ z₂ hNodes₁ hNodes₂
    change (Fa z₁/Fa z₂)*(Fb z₂/Fb z₁)=Complex.exp ((((b-a)/t:ℝ):ℂ)*(z₁-z₂))
    convert h using 1; ring
  have hGa' : verticalGraphCutValue GA z₁=(if P then 1 else 0) := by
    simp only [verticalGraphCutValue,hGa]
  have hGb' : verticalGraphCutValue GB z₁=(if P then 1 else 0) := by
    simp only [verticalGraphCutValue,hGb]
  rw [dyson_normalized_residue_kernel_exterior_eq x GA GB t a b cR cL z₁ z₂ hR₁ hR₂ hL₁ hL₂,hGa',hGb']
  exact residue_far_first_algebra P (Fa z₁/Fa z₂) (Fb z₂/Fb z₁) E X Y (z₁-z₂) hAB

theorem dyson_normalized_residue_far_second_eq {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (hNodes₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hNodes₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (P : Prop) [Decidable P]
    (hGa : (GA.path z₂.im).re < z₂.re ↔ P) (hGb : (GB.path z₂.im).re < z₂.re ↔ P) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let E := Complex.exp ((((b-a)/t:ℝ):ℂ)*(z₁-z₂))
    let X := verticalGraphCutValue GA z₁
    let Y := verticalGraphCutValue GB z₁
    dysonNormalizedFullResidueKernel x GA GB t a b cR cL z₁ z₂=
      (-(Fa z₁/Fa z₂)*X*(1-Y)+E*X*(1-(if P then 1 else 0))+
        (if P then 1 else 0)*(1-Y))/(z₁-z₂)^2 := by
  intro Fa E X Y
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  have hAB : (Fa z₁/Fa z₂)*(Fb z₂/Fb z₁)=E := by
    have h := dyson_gaussian_cross_observation_ratio x ht a b z₁ z₂ hNodes₁ hNodes₂
    change (Fa z₁/Fa z₂)*(Fb z₂/Fb z₁)=Complex.exp ((((b-a)/t:ℝ):ℂ)*(z₁-z₂))
    convert h using 1; ring
  have hGa' : verticalGraphCutValue GA z₂=(if P then 1 else 0) := by
    simp only [verticalGraphCutValue,hGa]
  have hGb' : verticalGraphCutValue GB z₂=(if P then 1 else 0) := by
    simp only [verticalGraphCutValue,hGb]
  rw [dyson_normalized_residue_kernel_exterior_eq x GA GB t a b cR cL z₁ z₂ hR₁ hR₂ hL₁ hL₂,hGa',hGb']
  exact residue_far_second_algebra P (Fa z₁/Fa z₂) (Fb z₂/Fb z₁) E X Y (z₁-z₂) hAB

end
end AggarwalHuang
