import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One-sided geometric Toeplitz symbols

The finite-band inverse of the one-sided geometric transfer matrix is the
binomial polynomial. Its coefficients are used to avoid a general theorem
on asymptotics of inverses of Toeplitz matrices.
-/

namespace SixVertexJams.SchurProcess

open PowerSeries
open scoped PowerSeries

noncomputable section

/-- Coefficients for the transfer of `m` upward geometric steps. -/
def geometricTransferSeries (a : ℝ) (m : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.rescale a ((PowerSeries.invOneSubPow ℝ m : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)

/-- The finite-band inverse polynomial. -/
def geometricInversePolynomial (a : ℝ) (m : ℕ) : Polynomial ℝ :=
  (1 - Polynomial.C a * Polynomial.X) ^ m

def geometricTransferCoeff (a : ℝ) (m k : ℕ) : ℝ :=
  PowerSeries.coeff k (geometricTransferSeries a m)

def geometricInverseCoeff (a : ℝ) (m k : ℕ) : ℝ :=
  (geometricInversePolynomial a m).coeff k

@[simp] theorem geometricTransferSeries_zero (a : ℝ) :
    geometricTransferSeries a 0 = 1 := by
  simp [geometricTransferSeries, PowerSeries.invOneSubPow_zero]

theorem geometricTransferSeries_succ (a : ℝ) (m : ℕ) :
    geometricTransferSeries a (m + 1) =
      geometricTransferSeries a m * (PowerSeries.mk fun k => a ^ k) := by
  have hBase (k : ℕ) : geometricTransferSeries a k =
      PowerSeries.rescale a ((PowerSeries.mk 1 : ℝ⟦X⟧) ^ k) := by
    cases k with
    | zero => simp [geometricTransferSeries, PowerSeries.invOneSubPow_zero]
    | succ k =>
      rw [geometricTransferSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
        PowerSeries.mk_one_pow_eq_mk_choose_add]
  rw [hBase, hBase, pow_succ, map_mul]
  congr 1
  ext k
  simp [PowerSeries.coeff_rescale]

theorem geometricTransferCoeff_succ (a : ℝ) (m k : ℕ) :
    geometricTransferCoeff a (m + 1) k = ∑ p ∈ Finset.antidiagonal k,
      geometricTransferCoeff a m p.1 * a ^ p.2 := by
  simp [geometricTransferCoeff, geometricTransferSeries_succ, PowerSeries.coeff_mul]

theorem geometricTransferCoeff_nonneg {a : ℝ} (ha : 0 ≤ a) (m k : ℕ) :
    0 ≤ geometricTransferCoeff a m k := by
  induction m generalizing k with
  | zero =>
    rw [geometricTransferCoeff, geometricTransferSeries_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [geometricTransferCoeff_succ]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih _) (pow_nonneg ha _)

theorem summable_geometricTransferCoeff {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (m : ℕ) :
    Summable (geometricTransferCoeff a m) := by
  induction m with
  | zero =>
    exact (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.congr fun k => by
      simp [geometricTransferCoeff, PowerSeries.coeff_one]
  | succ m ih =>
    have h₁ : Summable (fun k : ℕ => ‖geometricTransferCoeff a m k‖) :=
      ih.congr fun k => (Real.norm_of_nonneg (geometricTransferCoeff_nonneg ha m k)).symm
    have h₂ : Summable (fun k : ℕ => ‖a ^ k‖) :=
      (summable_geometric_of_lt_one ha ha').congr fun k => (Real.norm_of_nonneg (pow_nonneg ha k)).symm
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm h₁ h₂).of_norm.congr
      fun k => (geometricTransferCoeff_succ a m k).symm

theorem geometricTransferCoeff_le_tsum {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (m k : ℕ) :
    geometricTransferCoeff a m k ≤ ∑' j, geometricTransferCoeff a m j :=
  (summable_geometricTransferCoeff ha ha' m).le_tsum k
    (fun j _ => geometricTransferCoeff_nonneg ha m j)

theorem geometricInverseCoeff_eq_zero {a : ℝ} {m k : ℕ} (hk : m < k) :
    geometricInverseCoeff a m k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt _ hk
  have hDeg : (1 - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
    have h₁ : (1 : Polynomial ℝ).natDegree ≤ 1 := by simp
    have h₂ : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    simpa only [max_self] using Polynomial.natDegree_sub_le_of_le h₁ h₂
  exact Polynomial.natDegree_pow_le.trans (by
    simpa only [mul_one] using Nat.mul_le_mul_left m hDeg)

theorem geometricTransferSeries_mul_inverse (a : ℝ) (m : ℕ) :
    geometricTransferSeries a m * (geometricInversePolynomial a m : ℝ⟦X⟧) = 1 := by
  have hInv : ((↑(geometricInversePolynomial a m) : ℝ⟦X⟧)) =
      PowerSeries.rescale a ((1 - PowerSeries.X) ^ m) := by
    simp [geometricInversePolynomial, PowerSeries.rescale_X]
  rw [hInv, geometricTransferSeries, ← map_mul]
  have hUnit : (↑((PowerSeries.invOneSubPow ℝ m)⁻¹) : ℝ⟦X⟧) = (1 - PowerSeries.X) ^ m := by
    cases m <;> rfl
  rw [← hUnit, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

theorem geometricTransfer_inverse_convolution (a : ℝ) (m k : ℕ) :
    (∑ p ∈ Finset.antidiagonal k, geometricTransferCoeff a m p.1 *
      geometricInverseCoeff a m p.2) = if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k) (geometricTransferSeries_mul_inverse a m)
  simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one, geometricTransferCoeff,
    geometricInverseCoeff, eq_comm] using h

theorem geometricInverse_transfer_convolution_cancel (a : ℝ) {p N : ℕ} (hp : p ≤ N)
    (k : ℕ) :
    (∑ ij ∈ Finset.antidiagonal k, geometricInverseCoeff a N ij.1 *
      geometricTransferCoeff a (N-p) ij.2) = geometricInverseCoeff a p k := by
  have h : (geometricInversePolynomial a N : ℝ⟦X⟧) *
      geometricTransferSeries a (N-p) = (geometricInversePolynomial a p : ℝ⟦X⟧) := by
    have he : geometricInversePolynomial a N =
        geometricInversePolynomial a p * geometricInversePolynomial a (N-p) := by
      unfold geometricInversePolynomial
      rw [← pow_add, Nat.add_sub_cancel' hp]
    rw [he, Polynomial.coe_mul, mul_assoc, mul_comm (_ : ℝ⟦X⟧) (geometricTransferSeries a (N-p)),
      geometricTransferSeries_mul_inverse, mul_one]
  have hh := congrArg (PowerSeries.coeff k) h
  simpa [PowerSeries.coeff_mul, geometricInverseCoeff, geometricTransferCoeff] using hh

end

end SixVertexJams.SchurProcess
