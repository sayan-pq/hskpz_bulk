import SixVertexJams.SchurLatticeMarks

/-!
# Extended kernel on finite subsets of the countable particle lattice
-/

namespace SixVertexJams.SchurProcess

open Matrix
open scoped Classical

noncomputable section

/-- The one-particle transfer from the initial ordered vacuum ranks to
the final ordered vacuum ranks, before inserting marks. -/
def latticeEndpointMatrix {k : ℕ} (P : ℕ → LatticeTransfer) (T : ℕ)
    (x y : Fin k → ℤ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => latticeTransferInterval P 0 T (x i) (y j)

def latticeLeftMatrix {k : ℕ} (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ))
    (x : Fin k → ℤ) : Matrix (Fin k) S ℝ :=
  Matrix.of fun i q => latticeTransferInterval P 0 q.val.1 (x i) q.val.2

def latticeRightMatrix {k : ℕ} (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ))
    (T : ℕ) (y : Fin k → ℤ) : Matrix S (Fin k) ℝ :=
  Matrix.of fun p j => latticeTransferInterval P p.val.1 (T-p.val.1) p.val.2 (y j)

def latticeForwardMatrix (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ)) : Matrix S S ℝ :=
  Matrix.of fun p q => if p.val.1 < q.val.1 then
    latticeTransferInterval P p.val.1 (q.val.1-p.val.1) p.val.2 q.val.2 else 0

def extendedLatticeKernel {k : ℕ} (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ))
    (T : ℕ) (x y : Fin k → ℤ) : Matrix S S ℝ :=
  latticeRightMatrix P S T y * (latticeEndpointMatrix P T x y)⁻¹ * latticeLeftMatrix P S x -
    latticeForwardMatrix P S

private def latticeScalarMatrix {α : Type*} [DecidableEq α] (t : ℝ) : Matrix α α ℝ :=
  Matrix.diagonal (fun _ => t)

private theorem sum_latticeSubtypes (S : Finset (ℕ × ℤ)) (f : ℕ × ℤ → ℝ) :
    (∑ q : S, f q.val) = ∑ q ∈ S, f q := by
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm

private theorem one_sub_latticeForward_scalar_det (P : ℕ → LatticeTransfer)
    (S : Finset (ℕ × ℤ)) (t : ℝ) :
    (1 - latticeForwardMatrix P S * latticeScalarMatrix t).det = 1 := by
  apply det_one_sub_of_strictly_forward (fun p : S => p.val.1)
  intro p q h
  rw [latticeScalarMatrix, Matrix.mul_diagonal, latticeForwardMatrix, Matrix.of_apply,
    if_neg (not_lt_of_ge h), zero_mul]

/-- Unnormalized marked partition determinant on a finite set of observed
sites. The one-body kernels themselves live on the entire integer lattice. -/
theorem det_latticeMarkedEndpoint {k : ℕ} (P : ℕ → LatticeTransfer)
    (S : Finset (ℕ × ℤ)) (T : ℕ) (t : ℝ) (ht : -1 ≤ t)
    (x y : Fin k → ℤ) (hTimes : ∀ q ∈ S, 0 < q.1 ∧ q.1 ≤ T)
    (hA : IsUnit (latticeEndpointMatrix P T x y).det) :
    (latticeEndpointMatrix (latticeMarkedSteps P S t ht) T x y).det =
      (latticeEndpointMatrix P T x y).det *
        (1 + extendedLatticeKernel P S T x y * latticeScalarMatrix t).det := by
  let A := latticeEndpointMatrix P T x y
  let L := latticeLeftMatrix P S x
  let R := latticeRightMatrix P S T y
  let Q := latticeForwardMatrix P S
  let D : Matrix S S ℝ := latticeScalarMatrix t
  let M := 1 - Q * D
  let Θ := latticeRightMatrix (latticeMarkedSteps P S t ht) S T y
  have hTheta : Θ = R + Q * D * Θ := by
    ext p j
    have hp := hTimes p.val p.property
    have hSum := latticeTransferInterval_marked P S t ht p.val.1 (T-p.val.1) p.val.2 (y j)
    rw [Nat.add_sub_of_le hp.2] at hSum
    change Θ p j = R p j + _ at hSum
    rw [hSum]
    change R p j + _ = R p j + ((Q * D) * Θ) p j
    congr 1
    rw [Matrix.mul_apply]
    simp only [D, latticeScalarMatrix, Matrix.mul_diagonal, Q, latticeForwardMatrix, Matrix.of_apply]
    rw [← sum_latticeSubtypes S (fun q : ℕ × ℤ => if p.val.1 < q.1 ∧ q.1 ≤ T then
      latticeTransferInterval P p.val.1 (q.1-p.val.1) p.val.2 q.2 * t *
        latticeTransferInterval (latticeMarkedSteps P S t ht) q.1 (T-q.1) q.2 (y j) else 0)]
    apply Finset.sum_congr rfl
    intro q _
    have hq := (hTimes q.val q.property).2
    by_cases hpq : p.val.1 < q.val.1 <;> simp [hpq, hq, Θ, latticeRightMatrix]
  have hM : M.det = 1 := one_sub_latticeForward_scalar_det P S t
  have hMunit : IsUnit M.det := hM ▸ isUnit_one
  have hSolve : M * Θ = R := by
    change (1 - Q * D) * Θ = R
    rw [Matrix.sub_mul, Matrix.one_mul]
    nth_rewrite 1 [hTheta]
    abel
  have hThetaSolve : Θ = M⁻¹ * R := by
    calc
      _ = (M⁻¹ * M) * Θ := by rw [Matrix.nonsing_inv_mul _ hMunit, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hSolve]
  have hMarked : latticeEndpointMatrix (latticeMarkedSteps P S t ht) T x y = A + L * D * Θ := by
    ext i j
    have h := latticeTransferInterval_marked P S t ht 0 T (x i) (y j)
    simp only [Nat.zero_add, Nat.sub_zero] at h
    change _ = A i j + _ at h
    change latticeTransferInterval (latticeMarkedSteps P S t ht) 0 T (x i) (y j) = _
    rw [h]
    change A i j + _ = A i j + ((L * D) * Θ) i j
    congr 1
    rw [Matrix.mul_apply]
    simp only [D, latticeScalarMatrix, Matrix.mul_diagonal, L, latticeLeftMatrix, Matrix.of_apply]
    rw [← sum_latticeSubtypes S (fun q : ℕ × ℤ => if 0 < q.1 ∧ q.1 ≤ T then
      latticeTransferInterval P 0 q.1 (x i) q.2 * t *
        latticeTransferInterval (latticeMarkedSteps P S t ht) q.1 (T-q.1) q.2 (y j) else 0)]
    apply Finset.sum_congr rfl
    intro q _
    have hq := hTimes q.val q.property
    simp [hq.1, hq.2, Θ, latticeRightMatrix]
  rw [hMarked, hThetaSolve, ← Matrix.mul_assoc]
  exact det_observation_resolvent A L R Q D hA hM

end

end SixVertexJams.SchurProcess
