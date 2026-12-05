module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Fredholm bounds for finite positive contractions -/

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

private theorem det_diagonal_le_det_diagonal_add_posSemidef
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (diagonal d).det ≤ (diagonal d + C).det := by
  let D := Matrix.detRowAlternating (n := ι) (R := ℝ)
  let f (s : Finset ι) := D (s.piecewise C.row (diagonal d).row)
  have hD : (diagonal d + C).det = ∑ s : Finset ι, f s := by
    rw [add_comm]
    change D (fun i ↦ C.row i + (diagonal d).row i) = _
    exact D.map_add_univ C.row (diagonal d).row
  have hf (s : Finset ι) : 0 ≤ f s := by
    have he : s.piecewise C.row (diagonal d).row =
        fun i ↦ (if i ∈ s then 1 else d i) • s.piecewise C.row (1 : Matrix ι ι ℝ).row i := by
      funext i j
      by_cases hi : i ∈ s
      · simp [Finset.piecewise,hi]
      · simp [Finset.piecewise,hi,Matrix.diagonal_apply,Matrix.one_apply]
    unfold f
    rw [he,D.map_smul_univ]
    have hminor : 0 ≤ D (s.piecewise C.row (1 : Matrix ι ι ℝ).row) := by
      change 0 ≤ det (Matrix.of (s.piecewise C.row (1 : Matrix ι ι ℝ).row))
      rw [Matrix.det_piecewise_one_eq_submatrix_det]
      exact (hC.submatrix Subtype.val).det_nonneg
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> simp [hd]) hminor
  have h0 : f ∅ = (diagonal d).det := by
    simp only [f,Finset.piecewise_empty]
    rfl
  rw [hD, ← h0]
  exact Finset.single_le_sum (fun s _ ↦ hf s) (Finset.mem_univ ∅)

/-- Adding a positive semidefinite matrix increases the determinant of
a positive semidefinite matrix. -/
theorem det_le_det_of_posSemidef_sub {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hAB : (B-A).PosSemidef) : A.det ≤ B.det := by
  let U := star hA.isHermitian.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  have hFA : F A = diagonal hA.isHermitian.eigenvalues :=
    hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hFC : (F (B-A)).PosSemidef := by
    unfold F
    rw [conjStarAlgAut_apply]
    exact hAB.mul_mul_conjTranspose_same _
  have hFB : F B = diagonal hA.isHermitian.eigenvalues + F (B-A) := by
    rw [← hFA,← map_add]
    congr 1
    abel
  calc
    A.det = (F A).det := (det_unitary_conjugate_real U A).symm
    _ = (diagonal hA.isHermitian.eigenvalues).det := by rw [hFA]
    _ ≤ (diagonal hA.isHermitian.eigenvalues + F (B-A)).det :=
      det_diagonal_le_det_diagonal_add_posSemidef _ hA.eigenvalues_nonneg hFC
    _ = B.det := by rw [← hFB]; exact det_unitary_conjugate_real U B

/-- The characteristic gap determinant of a finite positive contraction
is nonnegative and bounded above by the exponential of minus its trace. -/
theorem det_one_sub_nonneg_and_le_exp_neg_trace {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hI : ((1 : Matrix ι ι ℝ)-A).PosSemidef) :
    0 ≤ (1-A).det ∧ (1-A).det ≤ exp (-A.trace) := by
  refine ⟨hI.det_nonneg,?_⟩
  let U := star hA.isHermitian.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  let eigenvalue := hA.isHermitian.eigenvalues
  have hFA : F A = diagonal eigenvalue := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hFI : F (1-A) = diagonal (fun i ↦ 1-eigenvalue i) := by
    rw [map_sub,map_one,hFA,← Matrix.diagonal_one,← Matrix.diagonal_sub]
  have hDI : (diagonal (fun i ↦ 1-eigenvalue i)).PosSemidef := by
    rw [← hFI]
    unfold F
    rw [conjStarAlgAut_apply]
    exact hI.mul_mul_conjTranspose_same _
  have heigenvalue (i : ι) : 0 ≤ 1-eigenvalue i := by simpa only [diagonal_apply_eq] using (hDI.diag_nonneg (i := i))
  calc
    (1-A).det = (F (1-A)).det := (det_unitary_conjugate_real U _).symm
    _ = ∏ i, (1-eigenvalue i) := by rw [hFI,det_diagonal]
    _ ≤ ∏ i, exp (-eigenvalue i) := Finset.prod_le_prod₀ (fun i _ ↦ heigenvalue i) fun i _ ↦ by
      simpa only [sub_eq_add_neg,add_comm] using add_one_le_exp (-eigenvalue i)
    _ = exp (-A.trace) := by
      rw [← exp_sum, Finset.sum_neg_distrib,hA.isHermitian.trace_eq_sum_eigenvalues]
      rfl


/-- For positive contractions, the gap determinant decreases in the
positive semidefinite order of the kernels. -/
theorem det_one_sub_le_of_posSemidef_sub {A B : Matrix ι ι ℝ}
    (hB : ((1 : Matrix ι ι ℝ)-B).PosSemidef) (hAB : (B-A).PosSemidef) :
    (1-B).det ≤ (1-A).det := by
  apply det_le_det_of_posSemidef_sub hB
  convert hAB using 1
  abel

end HalfSpaceKPZ.Polymer
