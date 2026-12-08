import SixVertexJams.HermitianPolynomialInvariance
import SixVertexJams.HermitianOrderedDiagonalization
import SixVertexJams.HermitianPolynomialLift
import SixVertexJams.VandermondeRadial
import SixVertexJams.WeylPolynomialExt

/-!
# Hermitian polynomial heat evolution and the Vandermonde transform
-/

namespace SixVertexJams.Dyson

open MvPolynomial Matrix
open scoped BigOperators

noncomputable section

open SixVertexJams.Brownian

/-- Restrict a polynomial in Hermitian coordinates to the diagonal. -/
def polynomialDiagonalRestriction {n : ℕ} :
    MvPolynomial (HermitianCoordinate n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  bind₁ (Sum.elim X (fun _ => 0))

theorem eval_polynomialDiagonalRestriction {n : ℕ} (P : MvPolynomial (HermitianCoordinate n) ℝ)
    (x : Fin n → ℝ) :
    eval x (polynomialDiagonalRestriction P) = eval (diagonalHermitianCoordinates x) P := by
  unfold polynomialDiagonalRestriction
  change aeval x (bind₁ _ P) = aeval (diagonalHermitianCoordinates x) P
  rw [aeval_bind₁]
  congr 2
  funext k
  cases k <;> simp [diagonalHermitianCoordinates]

theorem eval_of_hermitianInvariantPolynomial {n : ℕ}
    (P : MvPolynomial (HermitianCoordinate n) ℝ) (hP : HermitianInvariantPolynomial P)
    (z : HermitianCoordinate n → ℝ) :
    eval z P = eval (finiteIncreasingEigenvalues (hermitianOfCoordinates z))
      (polynomialDiagonalRestriction P) := by
  let x := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  obtain ⟨U, hU⟩ := exists_unitary_diagonalize_increasing (hermitianOfCoordinates z)
  have he : unitaryHermitianCoordinates U (diagonalHermitianCoordinates x) = z := by
    apply hermitianOfCoordinates_injective
    rw [hermitianOfCoordinates_unitaryHermitianCoordinates]
    apply Subtype.ext
    change (U : Matrix (Fin n) (Fin n) ℂ) * (hermitianOfCoordinates (diagonalHermitianCoordinates x)).val *
        star (U : Matrix (Fin n) (Fin n) ℂ) = (hermitianOfCoordinates z).val
    rw [hermitianOfCoordinates_diagonal]
    exact hU.symm
  change eval z P = eval x (polynomialDiagonalRestriction P)
  rw [eval_polynomialDiagonalRestriction, ← (hP U (diagonalHermitianCoordinates x)), he]

private theorem fderiv_eval_rootPairStep {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    fderiv ℝ (fun z => eval z p) x ((x j - x i)⁻¹ • rootPairStep i j) =
      (eval x (pderiv j p) - eval x (pderiv i p)) / (x j - x i) := by
  rw [map_smul, rootPairStep, map_sub, fderiv_eval_mvPolynomial_apply, fderiv_eval_mvPolynomial_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul]
  ring

private theorem sum_upperPair_quotient {n : ℕ} (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    (Matrix.vandermonde x).det * (∑ ij : UpperPair n,
      fderiv ℝ (fun z => eval z p) x ((x ij.val.2 - x ij.val.1)⁻¹ • rootPairStep ij.val.1 ij.val.2)) =
      ∑ ij ∈ vandermondePairs n, ((Matrix.vandermonde x).det / (x ij.2 - x ij.1)) *
        (eval x (pderiv ij.2 p) - eval x (pderiv ij.1 p)) := by
  simp_rw [fderiv_eval_rootPairStep]
  rw [Finset.mul_sum]
  rw [sum_vandermondePairs_eq_subtype_sum]
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- Radial Laplacian intertwining as a polynomial identity. -/
theorem vandermonde_mul_diagonalRestriction_laplacian {n : ℕ}
    (P : MvPolynomial (HermitianCoordinate n) ℝ) (hP : HermitianInvariantPolynomial P) :
    vandermondePolynomial n * polynomialDiagonalRestriction (polynomialLaplacian P) =
      polynomialLaplacian (vandermondePolynomial n * polynomialDiagonalRestriction P) := by
  apply mvPolynomial_eq_of_eq_on_strictChamber
  intro x hx
  let p := polynomialDiagonalRestriction P
  have hp : (fun z => eval z P) = hermitianSpectralFunction (fun u => eval u p) :=
    funext fun z => eval_of_hermitianInvariantPolynomial P hP z
  have hLocal := realCoordinateLaplacian_hermitianSpectralFunction (fun z => eval z p)
    (contDiff_eval_mvPolynomial p) hx
  rw [← hp, realCoordinateLaplacian_eval_mvPolynomial, realCoordinateLaplacian_eval_mvPolynomial] at hLocal
  rw [map_mul, eval_vandermondePolynomial, eval_polynomialDiagonalRestriction, hLocal,
    eval_polynomialLaplacian_vandermonde_mul x hx.injective]
  rw [mul_add, mul_left_comm _ 2, sum_upperPair_quotient]

theorem hermitianInvariantPolynomial_iterate_laplacian {n : ℕ}
    (P : MvPolynomial (HermitianCoordinate n) ℝ) (hP : HermitianInvariantPolynomial P) (k : ℕ) :
    HermitianInvariantPolynomial ((polynomialLaplacian^[k]) P) := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hermitianInvariantPolynomial_laplacian ih

theorem vandermonde_mul_diagonalRestriction_iterate_laplacian {n : ℕ}
    (P : MvPolynomial (HermitianCoordinate n) ℝ) (hP : HermitianInvariantPolynomial P) (k : ℕ) :
    vandermondePolynomial n * polynomialDiagonalRestriction ((polynomialLaplacian^[k]) P) =
      (polynomialLaplacian^[k]) (vandermondePolynomial n * polynomialDiagonalRestriction P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      vandermonde_mul_diagonalRestriction_laplacian _ (hermitianInvariantPolynomial_iterate_laplacian P hP k),
      ih]

theorem hermitianLiftPolynomial_invariant {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    HermitianInvariantPolynomial (hermitianLiftPolynomial p hp) := by
  intro U z
  rw [eval_hermitianLiftPolynomial, eval_hermitianLiftPolynomial,
    hermitianOfCoordinates_unitaryHermitianCoordinates, finiteIncreasingEigenvalues_unitaryConjugateHermitian]

theorem polynomialDiagonalRestriction_hermitianLiftPolynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    polynomialDiagonalRestriction (hermitianLiftPolynomial p hp) = p := by
  apply mvPolynomial_eq_of_eq_on_strictChamber
  intro x hx
  rw [eval_polynomialDiagonalRestriction, eval_hermitianLiftPolynomial]
  have hIncr : x = finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x)) := by
    apply finiteIncreasingEigenvalues_eq_of_prod_eq _ _ hx.monotone
    rw [hermitianOfCoordinates_diagonal, Matrix.charpoly_diagonal]
  rw [← hIncr]

/-- Equality of Gaussian polynomial heat averages after the Vandermonde transform. -/
theorem vandermonde_mul_gaussianPolynomialShift_hermitianLiftPolynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.vandermonde x).det * gaussianPolynomialShift (hermitianLiftPolynomial p hp)
      (diagonalHermitianCoordinates x) (Real.sqrt t) =
      gaussianPolynomialShift (vandermondePolynomial n * p) x (Real.sqrt t) := by
  let P := hermitianLiftPolynomial p hp
  let Q := vandermondePolynomial n * p
  let K := max P.totalDegree Q.totalDegree
  have hP₀ : P.totalDegree ≤ K := le_max_left _ _
  have hQ₀ : Q.totalDegree ≤ K := le_max_right _ _
  have hP : P.totalDegree ≤ 2 * K + 1 := by omega
  have hQ : Q.totalDegree ≤ 2 * K + 1 := by omega
  change (Matrix.vandermonde x).det * gaussianPolynomialShift P
    (diagonalHermitianCoordinates x) (Real.sqrt t) = gaussianPolynomialShift Q x (Real.sqrt t)
  rw [gaussianPolynomialShift_sqrt_eq_polynomialHeatSeries P _ ht K hP,
    gaussianPolynomialShift_sqrt_eq_polynomialHeatSeries Q _ ht K hQ]
  unfold polynomialHeatSeries
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he := vandermonde_mul_diagonalRestriction_iterate_laplacian P (hermitianLiftPolynomial_invariant p hp) k
  change vandermondePolynomial n * polynomialDiagonalRestriction ((polynomialLaplacian^[k]) P) =
    (polynomialLaplacian^[k]) (vandermondePolynomial n * polynomialDiagonalRestriction (hermitianLiftPolynomial p hp)) at he
  rw [polynomialDiagonalRestriction_hermitianLiftPolynomial p hp] at he
  have hEval := congrArg (eval x) he
  simp only [map_mul, eval_vandermondePolynomial, eval_polynomialDiagonalRestriction] at hEval
  change _ = _ * eval x ((polynomialLaplacian^[k]) (vandermondePolynomial n * p))
  rw [← hEval]
  ring

end

end SixVertexJams.Dyson
