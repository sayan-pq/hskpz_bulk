import AggarwalHuang.FiniteNodeNewtonPoleDecomposition
import AggarwalHuang.DysonLeftGraphCountHolomorphic

/-! # The actual left count transform separates an analytic remainder from explicit source poles -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

def dysonCountSourceNodes {n : ℕ} (x : Fin n → ℝ) : List ℂ := List.ofFn (fun i => (x i:ℂ))

def dysonCountHolomorphicNumerator {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) (z : ℂ) : ℂ :=
  I*Complex.exp (-((z-(E:ℂ))^2/((2*t:ℝ):ℂ)))*
    ∫ y : ℝ,gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (verticalLinePoint c y)/
      (verticalLinePoint c y-z)^2

theorem finiteNodeDenominator_dysonCountSourceNodes {n : ℕ} (x : Fin n → ℝ) (z : ℂ) :
    finiteNodeDenominator (dysonCountSourceNodes x) z=(dysonStartingPolynomial x).eval z := by
  simp [finiteNodeDenominator,dysonCountSourceNodes,List.map_ofFn,dysonStartingPolynomial,Lagrange.eval_nodal]
  exact Fin.prod_ofFn _

theorem dysonVerticalCountKernel_eq_holomorphicNumerator_div_sourcePolynomial {n : ℕ}
    (x : Fin n → ℝ) (t E c : ℝ) (z : ℂ) :
    I*dysonVerticalCountKernel x t E c z=
      dysonCountHolomorphicNumerator x t E c z/(dysonStartingPolynomial x).eval z := by
  simp only [dysonVerticalCountKernel,gaussianInverseHeatIntegrand,dysonCountHolomorphicNumerator,
    mul_inv_rev,Complex.exp_neg,div_eq_mul_inv]
  ring

theorem differentiableOn_dysonCountHolomorphicNumerator {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) :
    DifferentiableOn ℂ (dysonCountHolomorphicNumerator x t E c) {z : ℂ | z.re < c} := by
  have hExp : Differentiable ℂ (fun z : ℂ => I*Complex.exp (-((z-(E:ℂ))^2/((2*t:ℝ):ℂ)))) := by fun_prop
  exact hExp.differentiableOn.mul (differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E c)

theorem differentiableOn_dysonCountSourceNewtonRemainder {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (hSource : ∀ i,x i < c) :
    DifferentiableOn ℂ (finiteNodeNewtonRemainder (dysonCountSourceNodes x)
      (dysonCountHolomorphicNumerator x t E c)) {z : ℂ | z.re < c} := by
  apply differentiableOn_finiteNodeNewtonRemainder _ (isOpen_lt Complex.continuous_re continuous_const)
    (differentiableOn_dysonCountHolomorphicNumerator x ht E c)
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hSource i

theorem dyson_left_graphCount_eq_sourceNewtonRemainder_add_poles {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) {z : ℂ}
    (hLeft : z.re < (G.path z.im).re) (hcz : z.re < c) (hNonreal : z.im ≠ 0) :
    dysonGraphCountIntegrand x t E G z=
      finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) z+
      finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) z := by
  rw [dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E c G hBound hVel hVelocity hLeft hcz,
    dysonVerticalCountKernel_eq_holomorphicNumerator_div_sourcePolynomial,
    ←finiteNodeDenominator_dysonCountSourceNodes]
  apply finiteNode_newton_pole_decomposition
  intro a ha he
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
  have h := congrArg Complex.im (he.trans hi.symm)
  exact hNonreal (by simpa only [Complex.ofReal_im] using h)

end
end AggarwalHuang
