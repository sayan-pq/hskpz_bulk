import SixVertexJams.SchurCountableCauchyBinet
import SixVertexJams.SchurSignedWeights
import SixVertexJams.GeometricToeplitzSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolutely summable one-particle transfers on the integer lattice
-/

namespace SixVertexJams.SchurProcess

open Matrix GeometricLPP

noncomputable section

/-- A nonnegative lattice kernel with uniformly bounded row total. -/
structure LatticeTransfer where
  value : ℤ → ℤ → ℝ
  nonneg : ∀ x y, 0 ≤ value x y
  rowSummable : ∀ x, Summable (value x)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  rowBound : ∀ x, (∑' y, value x y) ≤ bound

instance : CoeFun LatticeTransfer (fun _ => ℤ → ℤ → ℝ) := ⟨LatticeTransfer.value⟩

theorem LatticeTransfer.apply_le_bound (K : LatticeTransfer) (x y : ℤ) :
    K x y ≤ K.bound :=
  ((K.rowSummable x).le_tsum y (fun j _ => K.nonneg x j)).trans (K.rowBound x)

private theorem LatticeTransfer.summable_compose_row_prod (A B : LatticeTransfer) (x : ℤ) :
    Summable (fun p : ℤ × ℤ => A x p.1 * B p.1 p.2) := by
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (A.nonneg x p.1) (B.nonneg p.1 p.2))).mpr ?_
  constructor
  · exact fun y => (B.rowSummable y).mul_left (A x y)
  · have h (y : ℤ) : ∑' z, A x y * B y z = A x y * ∑' z, B y z :=
      (B.rowSummable y).tsum_mul_left _
    simp_rw [h]
    exact ((A.rowSummable x).mul_right B.bound).of_nonneg_of_le
      (fun y => mul_nonneg (A.nonneg x y) (tsum_nonneg (B.nonneg y)))
      (fun y => mul_le_mul_of_nonneg_left (B.rowBound y) (A.nonneg x y))

theorem LatticeTransfer.summable_pair_product (A B : LatticeTransfer) (x z : ℤ) :
    Summable (fun y => A x y * B y z) :=
  ((A.rowSummable x).mul_right B.bound).of_nonneg_of_le
    (fun y => mul_nonneg (A.nonneg x y) (B.nonneg y z))
    (fun y => mul_le_mul_of_nonneg_left (B.apply_le_bound y z) (A.nonneg x y))

/-- Compose the two transfers, summing over the intermediate integer height. -/
def LatticeTransfer.compose (A B : LatticeTransfer) : LatticeTransfer where
  value x z := ∑' y, A x y * B y z
  nonneg x z := tsum_nonneg fun y => mul_nonneg (A.nonneg x y) (B.nonneg y z)
  rowSummable x := (A.summable_compose_row_prod B x).prod_symm.prod
  bound := A.bound * B.bound
  bound_nonneg := mul_nonneg A.bound_nonneg B.bound_nonneg
  rowBound x := by
    have hP := A.summable_compose_row_prod B x
    have hS : Summable (fun p : ℤ × ℤ => A x p.2 * B p.2 p.1) := hP.prod_symm
    rw [← hS.tsum_prod]
    have hcomp : ∑' p : ℤ × ℤ, A x p.2 * B p.2 p.1 =
        ∑' p : ℤ × ℤ, A x p.1 * B p.1 p.2 :=
      (Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ => A x p.1 * B p.1 p.2)
    rw [hcomp, hP.tsum_prod]
    have h (y : ℤ) : ∑' z, A x y * B y z = A x y * ∑' z, B y z :=
      (B.rowSummable y).tsum_mul_left _
    simp_rw [h]
    calc
      _ ≤ ∑' y, A x y * B.bound :=
        (hP.prod.congr (fun y => h y)).tsum_le_tsum (fun y =>
          mul_le_mul_of_nonneg_left (B.rowBound y) (A.nonneg x y)) ((A.rowSummable x).mul_right _)
      _ = (∑' y, A x y) * B.bound := (A.rowSummable x).tsum_mul_right _
      _ ≤ _ := mul_le_mul_of_nonneg_right (A.rowBound x) B.bound_nonneg

theorem LatticeTransfer.compose_apply (A B : LatticeTransfer) (x z : ℤ) :
    A.compose B x z = ∑' y, A x y * B y z := rfl

/-- The rows of a weighted transfer can mark each visited arrival height. -/
def LatticeTransfer.mark (K : LatticeTransfer) (h : ℤ → ℝ)
    (h₀ : ∀ x, 0 ≤ h x) (C : ℝ) (hC : ∀ x, h x ≤ C) : LatticeTransfer where
  value x y := K x y * h y
  nonneg x y := mul_nonneg (K.nonneg x y) (h₀ y)
  rowSummable x := ((K.rowSummable x).mul_right C).of_nonneg_of_le
    (fun y => mul_nonneg (K.nonneg x y) (h₀ y))
    (fun y => mul_le_mul_of_nonneg_left (hC y) (K.nonneg x y))
  bound := K.bound * C
  bound_nonneg := mul_nonneg K.bound_nonneg ((h₀ 0).trans (hC 0))
  rowBound x := by
    have hsum := (K.rowSummable x).mul_right C
    calc
      _ ≤ ∑' y, K x y * C :=
        (hsum.of_nonneg_of_le (fun y => mul_nonneg (K.nonneg x y) (h₀ y))
          (fun y => mul_le_mul_of_nonneg_left (hC y) (K.nonneg x y))).tsum_le_tsum
          (fun y => mul_le_mul_of_nonneg_left (hC y) (K.nonneg x y)) hsum
      _ = (∑' y, K x y) * C := (K.rowSummable x).tsum_mul_right _
      _ ≤ _ := mul_le_mul_of_nonneg_right (K.rowBound x) ((h₀ 0).trans (hC 0))

theorem LatticeTransfer.summable_det_compose_terms {k : ℕ} (A B : LatticeTransfer)
    (x y : Fin k → ℤ) :
    Summable fun z : OrderedLatticeTuple k => ‖(Matrix.of fun i j => A (x i) (z.val j)).det *
      (Matrix.of fun i j => B (z.val i) (y j)).det‖ := by
  let F (i : Fin k) (z : ℤ) := A (x i) z
  let G (j : Fin k) (z : ℤ) := B z (y j)
  have h (i j : Fin k) : Summable (fun z => ‖F i z * G j z‖) :=
    (A.summable_pair_product B (x i) (y j)).congr fun z =>
      (Real.norm_of_nonneg (mul_nonneg (A.nonneg _ _) (B.nonneg _ _))).symm
  apply (det_countableTransfer_eq_tsum_ordered F G h).1.congr
  intro z
  let M := Matrix.of fun (i j : Fin k) => B (z.val i) (y j)
  change ‖(Matrix.of fun i j => A (x i) (z.val j)).det * Mᵀ.det‖ =
    ‖(Matrix.of fun i j => A (x i) (z.val j)).det * M.det‖
  rw [Matrix.det_transpose]

theorem LatticeTransfer.det_compose_eq_tsum {k : ℕ} (A B : LatticeTransfer) (x y : Fin k → ℤ) :
    (Matrix.of fun i j => A.compose B (x i) (y j)).det =
      ∑' z : OrderedLatticeTuple k, (Matrix.of fun i j => A (x i) (z.val j)).det *
        (Matrix.of fun i j => B (z.val i) (y j)).det := by
  let F (i : Fin k) (z : ℤ) := A (x i) z
  let G (j : Fin k) (z : ℤ) := B z (y j)
  have h (i j : Fin k) : Summable (fun z => ‖F i z * G j z‖) :=
    (A.summable_pair_product B (x i) (y j)).congr fun z =>
      (Real.norm_of_nonneg (mul_nonneg (A.nonneg _ _) (B.nonneg _ _))).symm
  have hDet := (det_countableTransfer_eq_tsum_ordered F G h).2
  change (Matrix.of fun i j => ∑' z, F i z * G j z).det = _
  rw [hDet]
  apply tsum_congr
  intro z
  let M := Matrix.of fun (i j : Fin k) => B (z.val i) (y j)
  change (Matrix.of fun i j => A (x i) (z.val j)).det * Mᵀ.det =
    (Matrix.of fun i j => A (x i) (z.val j)).det * M.det
  rw [Matrix.det_transpose]

end

end SixVertexJams.SchurProcess
