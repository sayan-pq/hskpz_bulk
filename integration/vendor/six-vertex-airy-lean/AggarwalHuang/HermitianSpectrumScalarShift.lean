import AggarwalHuang.HermitianDysonJoint
import SixVertexJams.HermitianPolynomialLift

/-! # A common scalar shift of the genuine ordered Hermitian spectrum -/
namespace AggarwalHuang
open Matrix Polynomial
open SixVertexJams.Dyson
noncomputable section

theorem hermitianCoordinateSpectrum_add_scalar {n : ℕ}
    (Z : HermitianCoordinates n) (u : ℝ) :
    hermitianCoordinateSpectrum (Z+diagonalHermitianCoordinates (fun _ : Fin n => u))=
      fun i => hermitianCoordinateSpectrum Z i+u := by
  symm
  apply finiteIncreasingEigenvalues_eq_of_prod_eq
  · intro i j hij
    exact add_le_add_left (monotone_finiteIncreasingEigenvalues _ hij) u
  · rw [hermitianOfCoordinates_add,hermitianOfCoordinates_diagonal]
    have hMat : (hermitianOfCoordinates Z).val+diagonal (fun _ : Fin n => (u:ℂ))=
        (hermitianOfCoordinates Z).val-scalar (Fin n) (-(u:ℂ)) := by
      ext i j
      by_cases hij : i=j <;> simp [Matrix.scalar,hij]
    rw [hMat,charpoly_sub_scalar,charpoly_eq_finiteIncreasingEigenvalues,Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp]
    rw [Complex.ofReal_add,Polynomial.C_add,Polynomial.C_neg]
    dsimp only [hermitianCoordinateSpectrum]
    ring

theorem hermitianCoordinateSpectrum_add_scalar_apply {n : ℕ}
    (Z : HermitianCoordinates n) (u : ℝ) (i : Fin n) :
    hermitianCoordinateSpectrum (Z+diagonalHermitianCoordinates (fun _ : Fin n => u)) i=
      hermitianCoordinateSpectrum Z i+u := by
  rw [hermitianCoordinateSpectrum_add_scalar]

end
end AggarwalHuang
