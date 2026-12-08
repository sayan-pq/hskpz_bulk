import SixVertexJams.PolynomialLaplacian
import Mathlib.LinearAlgebra.Vandermonde

namespace SixVertexJams.Dyson

open MvPolynomial Brownian Matrix Finset Equiv
open scoped BigOperators

noncomputable section

/-- The symbolic Vandermonde determinant in increasing chamber coordinates. -/
def vandermondePolynomial (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  (Matrix.vandermonde (fun i : Fin n => MvPolynomial.X (R := ℝ) i)).det

@[simp] theorem eval_vandermondePolynomial {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (vandermondePolynomial n) = (Matrix.vandermonde x).det := by
  unfold vandermondePolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde]

private theorem pderiv_prod_eq_zero {ι α : Type*} (r : ι)
    (s : Finset α) (p : α → MvPolynomial ι ℝ)
    (h : ∀ a ∈ s, pderiv r (p a) = 0) : pderiv r (∏ a ∈ s, p a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, h a (mem_insert_self ..), ih (fun b hb => h b (mem_insert_of_mem hb))]
    simp

private theorem pderiv_twice_X_pow {ι : Type*} (r : ι) (j : ℕ) :
    pderiv r (pderiv r ((MvPolynomial.X (R := ℝ) r) ^ j)) =
      (j : MvPolynomial ι ℝ) * ((j - 1 : ℕ) : MvPolynomial ι ℝ) * MvPolynomial.X r ^ (j - 2) := by
  rw [pderiv_pow, pderiv_X_self, mul_one, pderiv_mul, Derivation.map_natCast, zero_mul, zero_add,
    pderiv_pow, pderiv_X_self, mul_one, Nat.sub_sub]
  norm_num only
  rw [mul_assoc]

private def powerMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.vandermonde (fun i => MvPolynomial.X i)

private def secondPowerColumn {n : ℕ} (j : Fin n) (r : Fin n) : MvPolynomial (Fin n) ℝ :=
  (j.val : MvPolynomial (Fin n) ℝ) * ((j.val - 1 : ℕ) : MvPolynomial (Fin n) ℝ) *
    MvPolynomial.X r ^ (j.val - 2)

private theorem pderiv_twice_vandermondeMonomial {n : ℕ} (σ : Perm (Fin n)) (j : Fin n) :
    let V := powerMatrix n
    pderiv (σ j) (pderiv (σ j) (∏ k : Fin n, V (σ k) k)) =
      ∏ k : Fin n, (V.updateCol j (secondPowerColumn j)) (σ k) k := by
  let V := powerMatrix n
  let W := V.updateCol j (secondPowerColumn j)
  let U := ∏ k ∈ Finset.univ.erase j, V (σ k) k
  have hU : pderiv (σ j) U = 0 := by
    apply pderiv_prod_eq_zero
    intro k hk
    have h : σ k ≠ σ j := fun he => (Finset.mem_erase.mp hk).1 (σ.injective he)
    change pderiv (σ j) (MvPolynomial.X (R := ℝ) (σ k) ^ k.val) = 0
    rw [pderiv_pow, pderiv_X_of_ne h, mul_zero]
  have hFac : (∏ k : Fin n, V (σ k) k) = MvPolynomial.X (σ j) ^ j.val * U :=
    (Finset.mul_prod_erase Finset.univ (fun k => V (σ k) k) (Finset.mem_univ j)).symm
  have hFac' : (∏ k : Fin n, W (σ k) k) = secondPowerColumn j (σ j) * U := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => W (σ k) k) (Finset.mem_univ j)]
    have hj : W (σ j) j = secondPowerColumn j (σ j) := by simp [W]
    rw [hj]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have h : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [W, Matrix.updateCol_ne, h]
  change _ = ∏ k : Fin n, W (σ k) k
  rw [hFac, hFac', pderiv_mul, hU, mul_zero, add_zero, pderiv_mul, hU, mul_zero, add_zero,
    pderiv_twice_X_pow]
  rfl

private theorem polynomialLaplacian_vandermonde_sum {n : ℕ} :
    polynomialLaplacian (vandermondePolynomial n) =
      ∑ j : Fin n, ((powerMatrix n).updateCol j (secondPowerColumn j)).det := by
  classical
  rw [polynomialLaplacian_apply]
  change (∑ i : Fin n, pderiv i (pderiv i (powerMatrix n).det)) = _
  simp_rw [Matrix.det_apply', map_sum, pderiv_mul, Derivation.map_intCast, zero_mul, zero_add]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [pderiv_mul, Derivation.map_intCast, zero_mul, zero_add]
  rw [← Equiv.sum_comp σ (fun i => ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℝ) *
    pderiv i (pderiv i (∏ k : Fin n, powerMatrix n (σ k) k)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_twice_vandermondeMonomial σ j]

/-- The Vandermonde determinant is harmonic. In each updated column of
the Laplacian expansion the exponent is lowered by two. That column is
zero or a scalar multiple of another column. -/
theorem polynomialLaplacian_vandermondePolynomial (n : ℕ) :
    polynomialLaplacian (vandermondePolynomial n) = 0 := by
  rw [polynomialLaplacian_vandermonde_sum]
  apply Finset.sum_eq_zero
  intro j _
  let V := powerMatrix n
  let c : MvPolynomial (Fin n) ℝ := (j.val : MvPolynomial (Fin n) ℝ) *
    ((j.val - 1 : ℕ) : MvPolynomial (Fin n) ℝ)
  let k : Fin n := ⟨j.val - 2, (Nat.sub_le _ _).trans_lt j.isLt⟩
  have hCol : secondPowerColumn j = c • (fun r => V r k) := by
    funext r
    rfl
  rw [hCol, Matrix.det_updateCol_smul]
  by_cases hj : 2 ≤ j.val
  · have hk : k ≠ j := by
      intro he
      have hv := congrArg Fin.val he
      change j.val - 2 = j.val at hv
      omega
    rw [show powerMatrix n = V from rfl, Matrix.det_updateCol_eq_zero hk, mul_zero]
  · have hj' : j.val ≤ 1 := by omega
    have he : j.val - 1 = 0 := Nat.sub_eq_zero_of_le hj'
    simp [c, he]

end

end SixVertexJams.Dyson
