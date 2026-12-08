import Mathlib.LinearAlgebra.UnitaryGroup
import SixVertexJams.HermitianGaussianCoordinates
import SixVertexJams.GaussianPolynomialHeat
import SixVertexJams.PolynomialCoordinateDerivatives

/-!
# The polynomial Laplacian preserves Hermitian unitary invariance
-/

namespace SixVertexJams.Dyson

open Set Matrix MeasureTheory MvPolynomial
open scoped BigOperators

noncomputable section

open SixVertexJams.Brownian

/-- Polynomial invariance under conjugation by every complex unitary matrix. -/
def HermitianInvariantPolynomial {n : ℕ} (P : MvPolynomial (HermitianCoordinate n) ℝ) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (z : HermitianCoordinate n → ℝ),
    eval (unitaryHermitianCoordinates U z) P = eval z P

private theorem gaussianPolynomialShift_invariant {n : ℕ}
    {P : MvPolynomial (HermitianCoordinate n) ℝ} (hP : HermitianInvariantPolynomial P)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (z : HermitianCoordinate n → ℝ) (r : ℝ) :
    gaussianPolynomialShift P (unitaryHermitianCoordinates U z) r =
      gaussianPolynomialShift P z r := by
  let S := unitaryHermitianCoordinates U
  let μ := standardGaussianVectorMeasure (HermitianCoordinate n)
  let F (w : HermitianCoordinate n → ℝ) := eval (S z + r • w) P
  have hAffine : Continuous (fun w : HermitianCoordinate n → ℝ => S z + r • w) := by
    fun_prop
  have hF : Continuous F := (contDiff_eval_mvPolynomial P).continuous.comp hAffine
  have hS : Measurable S := S.toLinearMap.continuous_of_finiteDimensional.measurable
  have hμ : μ.map S = μ := gaussianPi_map_unitaryHermitianCoordinates U _
  change (∫ w, F w ∂μ) = ∫ w, eval (z + r • w) P ∂μ
  conv_lhs => rw [← hμ, integral_map hS.aemeasurable hF.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    change eval (S z + r • S w) P = eval (z + r • w) P
    rw [← map_smul, ← map_add]
    exact hP U (z + r • w)

private def heatTimePolynomial {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (x : ι → ℝ) (K : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (K + 1), Polynomial.monomial k
    (eval x ((polynomialLaplacian^[k]) P) / ((2 : ℝ) ^ k * (k.factorial : ℝ)))

private theorem eval_heatTimePolynomial {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (x : ι → ℝ) (K : ℕ) (t : ℝ) :
    (heatTimePolynomial P x K).eval t = polynomialHeatSeries P x t K := by
  unfold heatTimePolynomial polynomialHeatSeries
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem coeff_one_heatTimePolynomial {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (x : ι → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (heatTimePolynomial P x K).coeff 1 = eval x (polynomialLaplacian P) / 2 := by
  unfold heatTimePolynomial
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_iff.mpr hK, if_true, Function.iterate_one, pow_one,
    Nat.factorial_one, Nat.cast_one, mul_one]

theorem hermitianInvariantPolynomial_laplacian {n : ℕ}
    {P : MvPolynomial (HermitianCoordinate n) ℝ} (hP : HermitianInvariantPolynomial P) :
    HermitianInvariantPolynomial (polynomialLaplacian P) := by
  intro U z
  let K := max 1 P.totalDegree
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hK₀ : P.totalDegree ≤ K := le_max_right _ _
  have hK : P.totalDegree ≤ 2 * K + 1 := by omega
  let S := unitaryHermitianCoordinates U
  let A := heatTimePolynomial P (S z) K
  let B := heatTimePolynomial P z K
  have he (t : ℝ) (ht : 0 < t) : A.eval t = B.eval t := by
    rw [show A.eval t = _ from eval_heatTimePolynomial P (S z) K t,
      show B.eval t = _ from eval_heatTimePolynomial P z K t,
      ← gaussianPolynomialShift_sqrt_eq_polynomialHeatSeries P (S z) ht.le K hK,
      ← gaussianPolynomialShift_sqrt_eq_polynomialHeatSeries P z ht.le K hK]
    exact gaussianPolynomialShift_invariant hP U z (Real.sqrt t)
  have hEq : A = B := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
    intro t ht
    change (A - B).eval t = 0
    rw [Polynomial.eval_sub, he t ht, sub_self]
  have h := congrArg (fun a : Polynomial ℝ => a.coeff 1) hEq
  change (heatTimePolynomial P (S z) K).coeff 1 = (heatTimePolynomial P z K).coeff 1 at h
  rw [coeff_one_heatTimePolynomial _ _ hK₁, coeff_one_heatTimePolynomial _ _ hK₁] at h
  exact (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp h

end

end SixVertexJams.Dyson
