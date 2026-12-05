module

public import HalfSpaceKPZ.Polymer.FredholmFiniteMatrix

/-! # Fredholm matrix bounds for signed count tilts -/

public section

open Matrix Real Unitary
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_unitary_conjugate_real (U : unitary (Matrix ι ι ℝ)) (M : Matrix ι ι ℝ) :
    det (conjStarAlgAut ℝ _ U M) = det M := by
  rw [conjStarAlgAut_apply, det_mul, det_mul]
  calc
    _ = det M * (det (↑U : Matrix ι ι ℝ) * det (star U : Matrix ι ι ℝ)) := by ring
    _ = _ := by
      rw [← det_mul]
      change det M * det ((↑U : Matrix ι ι ℝ) * ((star U : unitary (Matrix ι ι ℝ)) : Matrix ι ι ℝ)) = _
      rw [coe_mul_star_self, det_one, mul_one]

/-- The determinant of a signed scalar perturbation of a positive
contraction is bounded by the exponential of the signed trace. -/
theorem det_one_add_smul_le_exp_trace_of_positiveContraction {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hI : ((1 : Matrix ι ι ℝ)-A).PosSemidef)
    {r : ℝ} (hr : -1 ≤ r) : (1+r • A).det ≤ exp (r*A.trace) := by
  let U := star hA.isHermitian.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  let eig := hA.isHermitian.eigenvalues
  have hFA : F A = diagonal eig := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hI' : F (1-A) = diagonal (fun i ↦ 1-eig i) := by
    rw [map_sub,map_one,hFA,← Matrix.diagonal_one,← Matrix.diagonal_sub]
  have hID : (diagonal (fun i ↦ 1-eig i)).PosSemidef := by
    rw [← hI']
    unfold F
    rw [conjStarAlgAut_apply]
    exact hI.mul_mul_conjTranspose_same _
  have hUp (i : ι) : eig i ≤ 1 :=
    sub_nonneg.mp (by simpa only [diagonal_apply_eq] using hID.diag_nonneg (i := i))
  have hLow (i : ι) : 0 ≤ eig i := hA.eigenvalues_nonneg i
  have hFactor (i : ι) : 0 ≤ 1+r*eig i := by
    nlinarith only [mul_le_mul_of_nonneg_right hr (hLow i),hUp i]
  have hFB : F (1+r • A) = diagonal (fun i ↦ 1+r*eig i) := by
    rw [map_add,map_one,map_smul,hFA]
    ext i j
    by_cases e : i = j
    · subst j
      simp
    · simp [e]
  calc
    _ = (F (1+r • A)).det := (det_unitary_conjugate_real U _).symm
    _ = ∏ i, (1+r*eig i) := by rw [hFB,det_diagonal]
    _ ≤ ∏ i, exp (r*eig i) := Finset.prod_le_prod₀ (fun i _ ↦ hFactor i) fun i _ ↦ by
      simpa only [add_comm] using add_one_le_exp (r*eig i)
    _ = _ := by rw [← exp_sum,← Finset.mul_sum,hA.isHermitian.trace_eq_sum_eigenvalues]; rfl

end HalfSpaceKPZ.Polymer
