import SixVertexJams.GeometricToeplitzSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Analytic geometric transfer series on a disk -/

namespace SixVertexJams.SchurProcess

open scoped PowerSeries

noncomputable section

theorem geometricTransferCoeff_rescale (a : ℝ) (m k : ℕ) :
    geometricTransferCoeff a m k = a^k*geometricTransferCoeff 1 m k := by
  unfold geometricTransferCoeff geometricTransferSeries
  simp [PowerSeries.coeff_rescale]

theorem summable_norm_geometricTransferCoeff_mul_pow {a : ℝ} (ha : 0 ≤ a) (z : ℂ)
    (hz : a*‖z‖ < 1) (m : ℕ) :
    Summable (fun k : ℕ => ‖(geometricTransferCoeff a m k : ℂ)*z^k‖) := by
  apply (summable_geometricTransferCoeff (mul_nonneg ha (norm_nonneg z)) hz m).congr
  intro k
  rw [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (geometricTransferCoeff_nonneg ha m k)]
  rw [geometricTransferCoeff_rescale (a*‖z‖) m k, geometricTransferCoeff_rescale a m k, mul_pow]
  ring

theorem geometricTransferCoeff_hasSum_mul_pow {a : ℝ} (ha : 0 ≤ a) (z : ℂ)
    (hz : a*‖z‖ < 1) (m : ℕ) :
    HasSum (fun k : ℕ => (geometricTransferCoeff a m k : ℂ)*z^k)
      (((1 - (a : ℂ)*z)⁻¹)^m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    have hc (k : ℕ) : (geometricTransferCoeff a 0 k : ℂ)*z^k = if k=0 then 1 else 0 := by
      unfold geometricTransferCoeff
      rw [geometricTransferSeries_zero, PowerSeries.coeff_one]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp [hk]
    simp_rw [hc]
    exact hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  | succ m ih =>
    let f (k : ℕ) := (geometricTransferCoeff a m k : ℂ)*z^k
    let g (k : ℕ) := ((a : ℂ)*z)^k
    have hF : Summable (fun k => ‖f k‖) := summable_norm_geometricTransferCoeff_mul_pow ha z hz m
    have hnorm : ‖(a : ℂ)*z‖ < 1 := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha] using hz
    have hG : Summable (fun k => ‖g k‖) := by
      simp only [g, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) hnorm
    have hs : HasSum (fun k => ∑ pq ∈ Finset.antidiagonal k, f pq.1*g pq.2)
        ((∑' k, f k)*(∑' k, g k)) := by
      have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG).of_norm.hasSum
      rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG] at h
    change HasSum f _ at ih
    rw [ih.tsum_eq, show (∑' k, g k) = (1-(a : ℂ)*z)⁻¹ from
      tsum_geometric_of_norm_lt_one hnorm, ← pow_succ] at hs
    have hC (k : ℕ) : (∑ pq ∈ Finset.antidiagonal k, f pq.1*g pq.2) =
        (geometricTransferCoeff a (m+1) k : ℂ)*z^k := by
      rw [geometricTransferCoeff_succ, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro pq hpq
      simp only [f, g, mul_pow, Complex.ofReal_mul, ← Complex.ofReal_pow]
      rw [← Finset.mem_antidiagonal.mp hpq, pow_add]
      ring
    simp_rw [hC] at hs
    exact hs

theorem eval_geometricInversePolynomial_complex (a : ℝ) (m : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (m+1), (geometricInverseCoeff a m k : ℂ)*z^k =
      (1-(a : ℂ)*z)^m := by
  have hDeg : (geometricInversePolynomial a m).natDegree ≤ m := by
    unfold geometricInversePolynomial
    apply Polynomial.natDegree_pow_le.trans
    have h₁ : (1 : Polynomial ℝ).natDegree ≤ 1 := by simp
    have h₂ : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add])
    have h : (1 - Polynomial.C a*Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_sub_le_of_le h₁ h₂
    simpa only [one_mul, mul_one] using Nat.mul_le_mul_left m h
  have h : (geometricInversePolynomial a m).eval₂ Complex.ofRealHom z =
      ∑ k ∈ Finset.range (m+1), ((geometricInversePolynomial a m).coeff k : ℂ)*z^k :=
    Polynomial.eval₂_eq_sum_range' Complex.ofRealHom (Nat.lt_succ_of_le hDeg) z
  unfold geometricInverseCoeff
  rw [← h]
  rw [geometricInversePolynomial, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rfl

end

end SixVertexJams.SchurProcess
