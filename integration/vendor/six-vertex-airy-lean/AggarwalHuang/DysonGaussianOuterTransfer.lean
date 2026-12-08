import AggarwalHuang.DysonEnclosingTwoPoleTransfer

/-! # Exact outer deformation of the actual Gaussian covariance resolvent -/
namespace AggarwalHuang
open Complex Finset MeasureTheory Metric Polynomial Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 800000

theorem enclosingContour_inverseGaussian_twoExteriorPoles_eq_circle {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,x i ∈ Ioo a b)
    {w₁ w₂ c : ℂ} (hRight : b < w₁.re)
    (hLeftL : ∀ u ∈ Icc a b,w₂.re < (Γ.lower.path u).re)
    (hLeftU : ∀ u ∈ Icc a b,w₂.re < (Γ.upper.path u).re)
    {r : ℝ} (hr : 0 < r) (hCircle : ∀ i,(x i:ℂ) ∈ ball c r)
    (hOutside₁ : w₁ ∉ closedBall c r) (hOutside₂ : w₂ ∉ closedBall c r) (t E : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Γ.integral (fun z => (F z)⁻¹/((w₁-z)*(w₂-z)))=
      ∮ z in C(c,r),(F z)⁻¹/((w₁-z)*(w₂-z)) := by
  intro F
  let P := dysonStartingPolynomial x
  let f (z : ℂ) := Complex.exp (-((z-(E:ℂ))^2/((2*t:ℝ):ℂ)))
  let C := P.eval w₁*P.eval w₂
  have hNode (w : ℂ) (hOut : w ∉ closedBall c r) (i : Fin n) : w ≠ (x i:ℂ) := fun he =>
    hOut (he.symm ▸ ball_subset_closedBall (hCircle i))
  have hP₁ : P.eval w₁ ≠ 0 := Lagrange.eval_nodal_not_at_node (s := Finset.univ)
    (fun i _ => hNode w₁ hOutside₁ i)
  have hP₂ : P.eval w₂ ≠ 0 := Lagrange.eval_nodal_not_at_node (s := Finset.univ)
    (fun i _ => hNode w₂ hOutside₂ i)
  have hC : C ≠ 0 := mul_ne_zero hP₁ hP₂
  have hf : Differentiable ℂ f := by dsimp only [f];fun_prop
  have hEq : (fun z => C*((F z)⁻¹/((w₁-z)*(w₂-z))))=
      (fun z => f z*P.eval w₁*P.eval w₂/((w₁-z)*(w₂-z)*P.eval z)) := by
    funext z
    dsimp only [C,F,f,gaussianInverseHeatIntegrand]
    rw [mul_inv_rev,←Complex.exp_neg]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  apply mul_left_cancel₀ hC
  rw [←Γ.integral_const_mul,←circleIntegral.integral_const_mul,hEq]
  exact enclosingContour_twoExteriorPoles_eq_circle hab Γ hx hInside hRight hLeftL hLeftU
    hr hCircle hOutside₁ hOutside₂ hf

end
end AggarwalHuang
