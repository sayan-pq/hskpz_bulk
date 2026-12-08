import AggarwalHuang.DysonLeftCrossStripNativeBound
import AggarwalHuang.DysonRightCrossStripNativeBound
import AggarwalHuang.PolynomialRadiusGaussianLimit

/-! # The actual left and right strip budgets vanish under polynomial native arc growth -/
namespace AggarwalHuang
open Complex Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem tendsto_dyson_left_closing_strip_budget_mul_velocity_zero
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) (GA : VerticalGraph) (L X W : α → ℝ) (hL : Tendsto L l atTop)
    {CX CW : ℝ} (hCX : 0 ≤ CX) (d k : ℕ)
    (hGrowth : ∀ᶠ q in l,0 ≤ X q ∧ X q ≤ CX*(1+L q)^d ∧
      0 ≤ W q ∧ W q ≤ CW*(1+L q)^k) :
    Tendsto (fun q => dysonLeftCrossStripBudget x t a b GA (L q) (X q)*W q) l (𝓝 0) := by
  let D := gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial x) t b
  let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*
    (∫ y : ℝ,‖GA.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (GA.path y)‖)*
      polynomialCoeffNormSum D*Real.exp (1/t)
  have h := (tendsto_polynomial_radius_velocity_gaussian L X W hL hCX
    (show 0 < 1/(8*t) by positivity) d D.natDegree k hGrowth).const_mul C
  simp only [mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun q => by
    have hE : -(1/(8*t))*(L q)^2= -(L q)^2/(8*t) := by ring
    simp only [hE]
    dsimp only [C,D,dysonLeftCrossStripBudget]
    ring

theorem tendsto_dyson_right_closing_strip_budget_mul_velocity_zero
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) (GB : VerticalGraph) (L X W : α → ℝ) (hL : Tendsto L l atTop)
    {CX CW : ℝ} (hCX : 0 ≤ CX) (d k : ℕ)
    (hGrowth : ∀ᶠ q in l,0 ≤ X q ∧ X q ≤ CX*(1+L q)^d ∧
      0 ≤ W q ∧ W q ≤ CW*(1+L q)^k) :
    Tendsto (fun q => dysonRightCrossStripBudget x t a b GB (L q) (X q)*W q) l (𝓝 0) := by
  let D := gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial (fun i => -x i)) t (-a)
  let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖*
    (∫ y : ℝ,‖GB.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (GB.path y)‖)*
      polynomialCoeffNormSum D*Real.exp (1/t)
  have h := (tendsto_polynomial_radius_velocity_gaussian L X W hL hCX
    (show 0 < 1/(8*t) by positivity) d D.natDegree k hGrowth).const_mul C
  simp only [mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun q => by
    have hE : -(1/(8*t))*(L q)^2= -(L q)^2/(8*t) := by ring
    simp only [hE]
    dsimp only [C,D,dysonRightCrossStripBudget]
    ring

end
end AggarwalHuang
