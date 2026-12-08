import AggarwalHuang.GaussianLeftStripQuotientBound
import AggarwalHuang.DysonFarStripGaussianExactBound
import AggarwalHuang.OrderedLeftGaussianExponent

/-! # The original combined Gaussian quotient decays on the left closing strips -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 3000000

theorem norm_dyson_left_strip_normalized_gaussian_quotient_le {n : ℕ}
    (x : Fin n → ℝ) {t a b L A X : ℝ} (ht : 0 < t) (hab : b ≤ a) (hL : 0 ≤ L)
    (ha : 2*|a| ≤ L) (hb : 2*|b| ≤ L) (hSource : ∀ i,|x i| ≤ A) (hA : A+1 ≤ L)
    (z₁ z₂ : ℂ) (hLeft₁ : z₁.re ≤ -L) (hLeft₂ : z₂.re ≤ -L)
    (hX₁ : |z₁.re| ≤ X) (hX₂ : |z₂.re| ≤ X) (hY₁ : |z₁.im| ≤ 1) (hY₂ : |z₂.im| ≤ 1) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let D := gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial x) t b
    ‖(Fb z₁-Fb z₂)/(Fb z₁*Fa z₂*(z₁-z₂))‖ ≤
      polynomialCoeffNormSum D*(2+X)^D.natDegree*Real.exp (1/t)*Real.exp (-L^2/(8*t)) := by
  intro Fa Fb D
  let C := polynomialCoeffNormSum D*(2+X)^D.natDegree
  let e₀ := (min z₁.re z₂.re-b)^2/(2*t)
  let e₁ := (1-(z₁.re-b)^2)/(2*t)
  let e₂ := (1-(z₂.re-a)^2)/(2*t)
  have hX0 : 0 ≤ X := (abs_nonneg z₁.re).trans hX₁
  have hC : 0 ≤ C := mul_nonneg (polynomialCoeffNormSum_nonneg D) (pow_nonneg (by positivity) _)
  have hE₁ : z₁.re ≤ b := by linarith only [hLeft₁,hb,neg_le_abs b,hL]
  have hE₂ : z₂.re ≤ b := by linarith only [hLeft₂,hb,neg_le_abs b,hL]
  have hDiff : ‖(Fb z₁-Fb z₂)/(z₁-z₂)‖ ≤ C*Real.exp e₀ :=
    norm_gaussian_left_strip_difference_quotient_le (dysonStartingPolynomial x) ht b
      (min z₁.re z₂.re) X z₁ z₂ (min_le_left _ _) (min_le_right _ _) hE₁ hE₂ hX₁ hX₂ hY₁ hY₂
  have hFar₁ : A+1 ≤ |z₁.re| := by linarith only [hA,hLeft₁,neg_le_abs z₁.re]
  have hFar₂ : A+1 ≤ |z₂.re| := by linarith only [hA,hLeft₂,neg_le_abs z₂.re]
  have hInv₁ : ‖(Fb z₁)⁻¹‖ ≤ Real.exp e₁ := by
    have h := norm_inverse_gaussian_dyson_far_strip_sharp_le x ht b z₁.re A z₁.im hSource hFar₁ hY₁
    rw [show verticalLinePoint z₁.re z₁.im=z₁ from Complex.re_add_im z₁] at h
    exact h
  have hInv₂ : ‖(Fa z₂)⁻¹‖ ≤ Real.exp e₂ := by
    have h := norm_inverse_gaussian_dyson_far_strip_sharp_le x ht a z₂.re A z₂.im hSource hFar₂ hY₂
    rw [show verticalLinePoint z₂.re z₂.im=z₂ from Complex.re_add_im z₂] at h
    exact h
  have hFirst := mul_le_mul hDiff hInv₁ (norm_nonneg _) (mul_nonneg hC (Real.exp_nonneg e₀))
  have hAll := mul_le_mul hFirst hInv₂ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hC (Real.exp_nonneg e₀)) (Real.exp_nonneg e₁))
  have hEq : (Fb z₁-Fb z₂)/(Fb z₁*Fa z₂*(z₁-z₂))=
      ((Fb z₁-Fb z₂)/(z₁-z₂))*(Fb z₁)⁻¹*(Fa z₂)⁻¹ := by
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [hEq,norm_mul,norm_mul]
  apply hAll.trans
  have hExpo : e₀+e₁+e₂ ≤ 1/t-L^2/(8*t) :=
    ordered_left_gaussian_quotient_exponent_le ht hab hL ha hb hLeft₁ hLeft₂
  calc
    (C*Real.exp e₀*Real.exp e₁)*Real.exp e₂ = C*Real.exp (e₀+e₁+e₂) := by
      rw [Real.exp_add,Real.exp_add]
      ring
    _ ≤ C*Real.exp (1/t-L^2/(8*t)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpo) hC
    _ = _ := by
      rw [show 1/t-L^2/(8*t)=1/t+(-L^2/(8*t)) by ring,Real.exp_add]
      ring

end
end AggarwalHuang
