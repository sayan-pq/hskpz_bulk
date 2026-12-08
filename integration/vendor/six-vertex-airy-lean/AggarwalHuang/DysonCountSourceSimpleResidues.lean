import AggarwalHuang.FiniteNodeNewtonInterpolation
import AggarwalHuang.DysonCountSourcePoleDecomposition

/-! # Actual distinct-source count residues are explicit Gaussian-Lagrange coefficients -/
namespace AggarwalHuang
open Complex Set Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def dysonCountSourceResidue {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) (i : Fin n) : ℂ :=
  dysonCountHolomorphicNumerator x t E c (x i:ℂ)*
    Lagrange.nodalWeight Finset.univ (fun i => (x i:ℂ)) i

theorem dysonCountSourceResidue_eq_numerator_div_derivative {n : ℕ}
    (x : Fin n → ℝ) (t E c : ℝ) (i : Fin n) :
    dysonCountSourceResidue x t E c i=
      dysonCountHolomorphicNumerator x t E c (x i:ℂ)/
        (Polynomial.derivative (dysonStartingPolynomial x)).eval (x i:ℂ) := by
  rw [dysonCountSourceResidue,Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]
  rfl

theorem dysonCountSourceNewtonPolePart_eq_sum_simpleResidues {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (hx : StrictMono x) (t E c : ℝ) {z : ℂ} (hNonreal : z.im ≠ 0) :
    finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) z=
      ∑ i : Fin n,dysonCountSourceResidue x t E c i/(z-(x i:ℂ)) := by
  apply finiteNodeNewtonPolePart_ofFn_eq_sum_simplePoles (fun i => (x i:ℂ))
    (fun i j h => hx.injective (Complex.ofReal_injective h))
  intro i he
  exact hNonreal (by rw [he];simp only [Complex.ofReal_im])

theorem dyson_left_graphCount_eq_sourceNewtonRemainder_add_simpleResidues
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : MeasureTheory.AEStronglyMeasurable G.velocity MeasureTheory.volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) {z : ℂ}
    (hLeft : z.re < (G.path z.im).re) (hcz : z.re < c) (hNonreal : z.im ≠ 0) :
    dysonGraphCountIntegrand x t E G z=
      finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c) z+
      ∑ i : Fin n,dysonCountSourceResidue x t E c i/(z-(x i:ℂ)) := by
  rw [dyson_left_graphCount_eq_sourceNewtonRemainder_add_poles x ht E c G hBound hVel hVelocity hLeft hcz hNonreal,
    dysonCountSourceNewtonPolePart_eq_sum_simpleResidues x hx t E c hNonreal]

end
end AggarwalHuang
