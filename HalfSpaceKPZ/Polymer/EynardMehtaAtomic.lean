module

public import HalfSpaceKPZ.Polymer.FredholmFiniteAtomic
public import HalfSpaceKPZ.Polymer.EynardMehtaMatrix

/-! # Eynard–Mehta on finite weighted atoms -/

public section

open MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A finite weighted Fredholm determinant with a diagonal gap mask is
the Eynard–Mehta determinant of the masked propagation. -/
theorem gramFredholmDet_finite_eynardMehta {J ι : Type*}
    [Fintype J] [LinearOrder J] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (w d : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hd : ∀ j, 0 ≤ d j) (K : J → J → ℝ)
    (B H Q : Matrix J J ℝ) (F : Matrix ι J ℝ) (G : Matrix J ι ℝ)
    (M : Matrix ι ι ℝ) (hB : B.IsUpperTriangular) (hdiag : ∀ i, B i i = 0)
    (hH : H*(1-B) = 1) (hQ : (1-B*(1-Matrix.diagonal d))*Q = 1)
    (hM : M*(F*H*G) = 1)
    (hK : Matrix.of K * Matrix.diagonal w = H*G*M*F*H-(H-1)) :
    gramFredholmDet (∑ j : J, ENNReal.ofReal (w j*d j) • Measure.dirac j) K =
      M.det * (F*(1-Matrix.diagonal d)*Q*G).det := by
  rw [gramFredholmDet_finite_atomic (fun j ↦ w j*d j) (fun j ↦ mul_nonneg (hw j) (hd j))]
  have hdw : Matrix.diagonal (fun j ↦ w j*d j) = Matrix.diagonal w * Matrix.diagonal d :=
    (Matrix.diagonal_mul_diagonal w d).symm
  rw [hdw, ← Matrix.mul_assoc, hK]
  exact det_eynardMehta_gap_of_upperTriangular B H Q d F G M hB hdiag hH hQ hM

end HalfSpaceKPZ.Polymer
