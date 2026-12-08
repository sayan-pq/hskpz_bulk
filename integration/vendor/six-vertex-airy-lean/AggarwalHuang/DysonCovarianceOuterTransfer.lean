import AggarwalHuang.DysonGaussianOuterTransfer
import AggarwalHuang.DysonSeparatedKernelIntegrability

/-! # The actual covariance cycle transfers to two native enclosing contours -/
namespace AggarwalHuang
open Complex Finset MeasureTheory Metric Polynomial Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 800000

theorem DysonEnclosingContour.integral_integral_product {a b c d : ℝ}
    (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour c d)
    (C : ℂ) (f g : ℂ → ℂ) :
    Γ.integral (fun z => Δ.integral (fun w => C*f z*g w))=C*Γ.integral f*Δ.integral g := by
  simp_rw [Δ.integral_const_mul]
  have hEq : (fun z => C*f z*Δ.integral g)=(fun z => (C*Δ.integral g)*f z) := funext fun z => by ring
  rw [hEq,Γ.integral_const_mul]
  ring

theorem circleIntegral_integral_product (c : ℂ) (r : ℝ) (C : ℂ) (f g : ℂ → ℂ) :
    (∮ z in C(c,r),∮ w in C(c,r),C*f z*g w)=C*(∮ z in C(c,r),f z)*(∮ w in C(c,r),g w) := by
  simp_rw [circleIntegral.integral_const_mul]
  have hEq : (fun z => C*f z*(∮ w in C(c,r),g w))=
      (fun z => (C*(∮ w in C(c,r),g w))*f z) := funext fun z => by ring
  rw [hEq,circleIntegral.integral_const_mul]
  ring

def dysonCovarianceGaussianOuterKernel {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (w₁ w₂ z₁ z₂ : ℂ) : ℂ :=
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  (-(t:ℂ)^2*Fa w₁*Fb w₂)*
    ((Fb z₁)⁻¹/((w₁-z₁)*(w₂-z₁)))*((Fa z₂)⁻¹/((w₁-z₂)*(w₂-z₂)))

theorem dysonCovarianceGaussianOuterKernel_eq_phase {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (w₁ w₂ z₁ z₂ : ℂ)
    (hW₁ : ∀ i,w₁ ≠ (x i:ℂ)) (hW₂ : ∀ i,w₂ ≠ (x i:ℂ))
    (hZ₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hZ₂ : ∀ i,z₂ ≠ (x i:ℂ)) :
    dysonCovarianceGaussianOuterKernel x t a b w₁ w₂ z₁ z₂=
      -(t:ℂ)^2*Complex.exp (finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
        finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂)/
          ((w₁-z₁)*(w₂-z₂)*(w₁-z₂)*(w₂-z₁)) := by
  rw [show finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
      finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂=
    (finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁)+
      (finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂) by ring,
    Complex.exp_add,exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a b hW₁ hZ₁,
    exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t b a hW₂ hZ₂]
  dsimp only [dysonCovarianceGaussianOuterKernel]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem enclosingContours_covarianceGaussianKernel_eq_circles
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Γ₁ : DysonEnclosingContour a₁ b₁) (Γ₂ : DysonEnclosingContour a₂ b₂)
    {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} (hx : StrictMono x)
    (hInside₁ : ∀ i,x i ∈ Ioo a₁ b₁) (hInside₂ : ∀ i,x i ∈ Ioo a₂ b₂)
    {w₁ w₂ c : ℂ} (hRight₁ : b₁ < w₁.re) (hRight₂ : b₂ < w₁.re)
    (hLeft₁L : ∀ u ∈ Icc a₁ b₁,w₂.re < (Γ₁.lower.path u).re)
    (hLeft₁U : ∀ u ∈ Icc a₁ b₁,w₂.re < (Γ₁.upper.path u).re)
    (hLeft₂L : ∀ u ∈ Icc a₂ b₂,w₂.re < (Γ₂.lower.path u).re)
    (hLeft₂U : ∀ u ∈ Icc a₂ b₂,w₂.re < (Γ₂.upper.path u).re)
    {r : ℝ} (hr : 0 < r) (hCircle : ∀ i,(x i:ℂ) ∈ ball c r)
    (hOutside₁ : w₁ ∉ closedBall c r) (hOutside₂ : w₂ ∉ closedBall c r) (t a b : ℝ) :
    Γ₁.integral (fun z₁ => Γ₂.integral (fun z₂ => dysonCovarianceGaussianOuterKernel x t a b w₁ w₂ z₁ z₂))=
      ∮ z₁ in C(c,r),∮ z₂ in C(c,r),dysonCovarianceGaussianOuterKernel x t a b w₁ w₂ z₁ z₂ := by
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let C := -(t:ℂ)^2*Fa w₁*Fb w₂
  let f (z : ℂ) := (Fb z)⁻¹/((w₁-z)*(w₂-z))
  let g (z : ℂ) := (Fa z)⁻¹/((w₁-z)*(w₂-z))
  change Γ₁.integral (fun z₁ => Γ₂.integral (fun z₂ => C*f z₁*g z₂))=
    ∮ z₁ in C(c,r),∮ z₂ in C(c,r),C*f z₁*g z₂
  rw [Γ₁.integral_integral_product Γ₂,circleIntegral_integral_product,
    enclosingContour_inverseGaussian_twoExteriorPoles_eq_circle hab₁ Γ₁ hx hInside₁
      hRight₁ hLeft₁L hLeft₁U hr hCircle hOutside₁ hOutside₂ t b,
    enclosingContour_inverseGaussian_twoExteriorPoles_eq_circle hab₂ Γ₂ hx hInside₂
      hRight₂ hLeft₂L hLeft₂U hr hCircle hOutside₁ hOutside₂ t a]

end
end AggarwalHuang
