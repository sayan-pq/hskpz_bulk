import AggarwalHuang.DysonLeftStripNormalizedQuotient
import AggarwalHuang.DysonNegConjugateGaussian

/-! # The right closing-strip quotient inherits decay by exact source reflection -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem norm_gaussian_right_quotient_eq_reflected_left {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (z₁ z₂ : ℂ) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let F := fun E => gaussianInverseHeatIntegrand (dysonStartingPolynomial (fun i => -x i)) t E
    ‖(Fa z₁-Fa z₂)/(Fb z₁*Fa z₂*(z₁-z₂))‖=
      ‖(F (-a) (-conj z₂)-F (-a) (-conj z₁))/
        (F (-a) (-conj z₂)*F (-b) (-conj z₁)*((-conj z₂)-(-conj z₁)))‖ := by
  intro Fa Fb F
  have hNum : (-1:ℂ)^n*conj (Fa z₂)-(-1:ℂ)^n*conj (Fa z₁)=
      (-1:ℂ)^n*conj (Fa z₂-Fa z₁) := by rw [map_sub];ring
  have hDiff : (-conj z₂)-(-conj z₁)=conj (z₁-z₂) := by rw [map_sub];ring
  dsimp only [F]
  rw [gaussianInverseHeatIntegrand_neg_conj_source,gaussianInverseHeatIntegrand_neg_conj_source,
    gaussianInverseHeatIntegrand_neg_conj_source]
  change ‖(Fa z₁-Fa z₂)/(Fb z₁*Fa z₂*(z₁-z₂))‖=
    ‖((-1:ℂ)^n*conj (Fa z₂)-(-1:ℂ)^n*conj (Fa z₁))/
      (((-1:ℂ)^n*conj (Fa z₂))*((-1:ℂ)^n*conj (Fb z₁))*((-conj z₂)-(-conj z₁)))‖
  rw [hNum,hDiff]
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_conj]
  rw [norm_sub_rev (Fa z₂) (Fa z₁), mul_comm ‖Fa z₂‖ ‖Fb z₁‖]

theorem norm_dyson_right_strip_normalized_gaussian_quotient_le {n : ℕ}
    (x : Fin n → ℝ) {t a b L A X : ℝ} (ht : 0 < t) (hab : b ≤ a) (hL : 0 ≤ L)
    (ha : 2*|a| ≤ L) (hb : 2*|b| ≤ L) (hSource : ∀ i,|x i| ≤ A) (hA : A+1 ≤ L)
    (z₁ z₂ : ℂ) (hRight₁ : L ≤ z₁.re) (hRight₂ : L ≤ z₂.re)
    (hX₁ : |z₁.re| ≤ X) (hX₂ : |z₂.re| ≤ X) (hY₁ : |z₁.im| ≤ 1) (hY₂ : |z₂.im| ≤ 1) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let D := gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial (fun i => -x i)) t (-a)
    ‖(Fa z₁-Fa z₂)/(Fb z₁*Fa z₂*(z₁-z₂))‖ ≤
      polynomialCoeffNormSum D*(2+X)^D.natDegree*Real.exp (1/t)*Real.exp (-L^2/(8*t)) := by
  intro Fa Fb D
  rw [norm_gaussian_right_quotient_eq_reflected_left x t a b z₁ z₂]
  apply norm_dyson_left_strip_normalized_gaussian_quotient_le (fun i => -x i) ht (neg_le_neg hab) hL
    (by simpa only [abs_neg] using hb) (by simpa only [abs_neg] using ha)
    (fun i => by simpa only [abs_neg] using hSource i) hA (-conj z₂) (-conj z₁)
  · simpa only [Complex.neg_re,Complex.conj_re] using neg_le_neg hRight₂
  · simpa only [Complex.neg_re,Complex.conj_re] using neg_le_neg hRight₁
  · simpa only [Complex.neg_re,Complex.conj_re,abs_neg] using hX₂
  · simpa only [Complex.neg_re,Complex.conj_re,abs_neg] using hX₁
  · simpa only [Complex.neg_im,Complex.conj_im,neg_neg] using hY₂
  · simpa only [Complex.neg_im,Complex.conj_im,neg_neg] using hY₁

end
end AggarwalHuang
