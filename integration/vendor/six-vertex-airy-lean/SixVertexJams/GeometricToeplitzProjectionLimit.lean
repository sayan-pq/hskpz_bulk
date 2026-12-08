import SixVertexJams.GeometricToeplitzUniformInverse
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Removing the lower vacuum padding from geometric Toeplitz projections
-/

namespace SixVertexJams.SchurProcess

open Filter Matrix
open scoped Topology

noncomputable section

def geometricInversePairing (a : ℝ) (m i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j+1), geometricLowerInverse a m i k * geometricLowerInverse a m j k

theorem geometricToeplitzGram_inv_eq_pairing {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {m n : ℕ} (i j : Fin n) (hj : j.val + m < n) :
    (geometricToeplitzGram a m n)⁻¹ i j = geometricInversePairing a m i.val j.val := by
  rw [geometricToeplitzGram_inv_apply ha ha' i j hj, Matrix.mul_apply, geometricInversePairing]
  let C := geometricLowerInverse a m
  change (∑ k : Fin n, C i.val k.val * C j.val k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => C i.val k * C j.val k)]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt))
  intro k _ hk
  have hK : ¬ k ≤ j.val := by simp only [Finset.mem_range] at hk; omega
  simp [C, geometricLowerInverse, lowerToeplitz, hK]

/-- Projection term in a finite padded kernel converges to the half-line
projection built from its two banded inverse factors. -/
theorem tendsto_geometricToeplitzProjection {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (m : ℕ)
    (X Y : ℕ → ℝ) (hX : Summable (fun i => |X i|)) (hY : Summable (fun i => |Y i|)) :
    Tendsto (fun n : ℕ => ∑ i : Fin n, ∑ j : Fin n,
      X i.val * (geometricToeplitzGram a m n)⁻¹ i j * Y j.val) atTop
      (𝓝 (∑' p : ℕ × ℕ, X p.1 * geometricInversePairing a m p.1 p.2 * Y p.2)) := by
  let f (n : ℕ) (p : ℕ × ℕ) := if h : p.1 < n ∧ p.2 < n then
    X p.1 * (geometricToeplitzGram a m n)⁻¹ ⟨p.1,h.1⟩ ⟨p.2,h.2⟩ * Y p.2 else 0
  let g (p : ℕ × ℕ) := X p.1 * geometricInversePairing a m p.1 p.2 * Y p.2
  let M := geometricInverseRowBound a m ^ 2
  have hM : 0 ≤ M := sq_nonneg _
  have hS : Summable (fun p : ℕ × ℕ => (|X p.1| * |Y p.2|) * M) :=
    (hX.mul_of_nonneg hY (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right M
  have hB : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ × ℕ, ‖f n p‖ ≤ (|X p.1| * |Y p.2|) * M :=
    Eventually.of_forall fun n p => by
      unfold f
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_right_comm]
        exact mul_le_mul_of_nonneg_left (abs_geometricToeplitzGram_inv_le ha ha' m n _ _)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · rw [norm_zero]
        positivity
  have hG (p : ℕ × ℕ) : Tendsto (fun n => f n p) atTop (𝓝 (g p)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max p.1 (p.2+m))] with n hn
    have h : p.1 < n ∧ p.2 < n := ⟨(le_max_left _ _).trans_lt hn,
      (Nat.le_add_right _ _).trans_lt ((le_max_right _ _).trans_lt hn)⟩
    unfold f g
    rw [dif_pos h, geometricToeplitzGram_inv_eq_pairing ha ha' _ _ ((le_max_right _ _).trans_lt hn)]
  have h := tendsto_tsum_of_dominated_convergence hS hG hB
  apply h.congr
  intro n
  let E : (Fin n × Fin n) ↪ (ℕ × ℕ) :=
    ⟨fun p => (p.1.val,p.2.val), fun p q h => Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h))⟩
  have hrange : ∀ p : ℕ × ℕ, p ∉ Set.range E → f n p = 0 := by
    intro p hp
    have hh : ¬ (p.1 < n ∧ p.2 < n) := by
      intro h
      exact hp ⟨(⟨p.1,h.1⟩,⟨p.2,h.2⟩), rfl⟩
    exact dif_neg hh
  rw [← E.injective.tsum_eq (fun p hp => by
    by_contra h
    exact hp (hrange p h)), tsum_fintype, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact dif_pos ⟨i.isLt,j.isLt⟩

end

end SixVertexJams.SchurProcess
