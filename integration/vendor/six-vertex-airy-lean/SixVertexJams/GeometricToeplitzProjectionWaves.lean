import SixVertexJams.GeometricToeplitzProjectionLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The half-line inverse projection as a sum of reciprocal waves
-/

namespace SixVertexJams.SchurProcess

noncomputable section

private theorem functionSupport_geometricLowerInverse_row {a : ℝ} (m i : ℕ) :
    (Function.support (geometricLowerInverse a m i)).Finite := by
  apply (Finset.range (i+1)).finite_toSet.subset
  intro j hj
  by_contra! hj'
  simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hj'
  exact hj (if_neg (by omega : ¬ j ≤ i))

private theorem functionSupport_geometricLowerInverse_col {a : ℝ} (m j : ℕ) :
    (Function.support (fun i => geometricLowerInverse a m i j)).Finite := by
  apply (Finset.range (j+m+1)).finite_toSet.subset
  intro i hi
  by_contra! hi'
  simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hi'
  exact hi (lowerToeplitz_inverseCoeff_vanishes (by omega : j + m < i))

private theorem sum_abs_geometricLowerInverse_row (a : ℝ) (m i : ℕ) :
    (∑' j, |geometricLowerInverse a m i j|) ≤ geometricInverseRowBound a m := by
  let I : Fin (i+1) := ⟨i, Nat.lt_succ_self i⟩
  have h := sum_abs_geometricInversePolynomial_row a m (i+1) I
  change (∑ j : Fin (i+1), |geometricLowerInverse a m i j.val|) ≤ _ at h
  rw [Fin.sum_univ_eq_sum_range (fun j => |geometricLowerInverse a m i j|)] at h
  rw [tsum_eq_sum (s := Finset.range (i+1))]
  · exact h
  · intro j hj
    have h' : ¬ j ≤ i := by simp only [Finset.mem_range] at hj; omega
    simp [geometricLowerInverse, lowerToeplitz, h']

private theorem geometricLowerInverse_row_abs_le (a : ℝ) (m i k : ℕ) :
    |geometricLowerInverse a m i k| ≤ geometricInverseRowBound a m :=
  ((summable_of_finite_support ((functionSupport_geometricLowerInverse_row (a := a) m i).subset
    (fun _ h => fun e => h (by simp [e])))).le_tsum k (fun _ _ => abs_nonneg _)).trans
      (sum_abs_geometricLowerInverse_row a m i)

private theorem tsum_geometricInversePairing_eq (a : ℝ) (m i j : ℕ) :
    (∑' k : ℕ, geometricLowerInverse a m i k * geometricLowerInverse a m j k) =
      geometricInversePairing a m i j := by
  unfold geometricInversePairing
  apply tsum_eq_sum
  intro k hk
  have h : ¬ k ≤ j := by simp only [Finset.mem_range] at hk; omega
  simp [geometricLowerInverse, lowerToeplitz, h]

/-- Pairing one outer leg with a banded inverse column. -/
def geometricInverseWave (a : ℝ) (m : ℕ) (X : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (m+1), geometricInverseCoeff a m u * X (k+u)

theorem tsum_geometricLowerInverse_mul_eq_wave (a : ℝ) (m : ℕ) (X : ℕ → ℝ) (k : ℕ) :
    (∑' i, X i * geometricLowerInverse a m i k) = geometricInverseWave a m X k := by
  let E : ℕ ↪ ℕ := ⟨fun u => k+u, fun _ _ h => Nat.add_left_cancel h⟩
  have hZ (i : ℕ) (h : i ∉ Set.range E) :
      X i * geometricLowerInverse a m i k = 0 := by
    have hk : ¬ k ≤ i := by
      intro hL
      exact h ⟨i-k, by dsimp [E]; omega⟩
    simp [geometricLowerInverse, lowerToeplitz, hk]
  rw [← E.injective.tsum_eq (fun i hi => by by_contra h; exact hi (hZ i h))]
  simp only [geometricInverseWave]
  rw [tsum_eq_sum (s := Finset.range (m+1))]
  · apply Finset.sum_congr rfl
    intro i _
    change X (k+i) * lowerToeplitz (geometricInverseCoeff a m) (k+i) k =
      geometricInverseCoeff a m i * X (k+i)
    simp [lowerToeplitz, mul_comm]
  · intro i hi
    have h : m < i := by simp only [Finset.mem_range] at hi; omega
    change X (k+i) * lowerToeplitz (geometricInverseCoeff a m) (k+i) k = 0
    simp [lowerToeplitz, geometricInverseCoeff_eq_zero h]

set_option maxHeartbeats 1400000 in
theorem geometricToeplitzProjection_eq_wave_sum (a : ℝ) (m : ℕ) (X Y : ℕ → ℝ)
    (hX : Summable (fun i => |X i|)) (hY : Summable (fun i => |Y i|)) :
    (∑' p : ℕ × ℕ, X p.1 * geometricInversePairing a m p.1 p.2 * Y p.2) =
      ∑' k : ℕ, geometricInverseWave a m X k * geometricInverseWave a m Y k := by
  let C := geometricLowerInverse a m
  let L := geometricInverseRowBound a m
  let Z (s : (ℕ × ℕ) × ℕ) := X s.1.1 * C s.1.1 s.2 * (Y s.1.2 * C s.1.2 s.2)
  have hAbs (p : ℕ × ℕ) : Summable (fun k => |C p.1 k| * |C p.2 k|) := by
    apply summable_of_finite_support ((functionSupport_geometricLowerInverse_row (a := a) m p.1).subset ?_)
    intro k hk
    by_contra h
    have he : C p.1 k = 0 := not_ne_iff.mp h
    exact hk (by
      change |C p.1 k| * |C p.2 k| = 0
      rw [he, abs_zero, zero_mul])
  have hL : 0 ≤ L := geometricInverseRowBound_nonneg _ _
  have hB (p : ℕ × ℕ) : (∑' k, |C p.1 k| * |C p.2 k|) ≤ L*L := by
    have hsum : Summable (fun k => |C p.1 k|) :=
      summable_of_finite_support ((functionSupport_geometricLowerInverse_row (a := a) m p.1).subset
        (fun _ h => fun e => h (by simp [C,e])))
    calc
      _ ≤ ∑' k, |C p.1 k| * L := (hAbs p).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
        (geometricLowerInverse_row_abs_le a m p.2 k) (abs_nonneg _)) (hsum.mul_right _)
      _ = (∑' k, |C p.1 k|) * L := hsum.tsum_mul_right _
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_geometricLowerInverse_row _ _ _) hL
  have hs : Summable (fun p : ℕ × ℕ => (|X p.1| * |Y p.2|) * (L*L)) :=
    (hX.mul_of_nonneg hY (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right _
  have hAbsEq (p : ℕ × ℕ) (k : ℕ) :
      |Z (p,k)| = (|X p.1| * |Y p.2|) * (|C p.1 k| * |C p.2 k|) := by
    simp only [Z, abs_mul]
    ring
  have hZ : Summable (fun s => |Z s|) := by
    apply (summable_prod_of_nonneg (fun s => abs_nonneg (Z s))).mpr
    constructor
    · intro p
      simp_rw [hAbsEq]
      exact (hAbs p).mul_left _
    · simp_rw [hAbsEq, fun p => (hAbs p).tsum_mul_left (|X p.1| * |Y p.2|)]
      exact hs.of_nonneg_of_le
        (fun _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (fun p => mul_le_mul_of_nonneg_left (hB p) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hZZ : Summable Z := hZ.of_norm
  calc
    _ = ∑' p : ℕ × ℕ, ∑' k : ℕ, Z (p,k) := by
      apply tsum_congr
      intro p
      rw [← tsum_geometricInversePairing_eq]
      have h : Summable (fun k => C p.1 k * C p.2 k) := by
        apply summable_of_finite_support ((functionSupport_geometricLowerInverse_row (a := a) m p.1).subset ?_)
        intro k hk
        by_contra h
        have he : C p.1 k = 0 := not_ne_iff.mp h
        exact hk (by
          change C p.1 k * C p.2 k = 0
          rw [he, zero_mul])
      rw [← h.tsum_mul_left, ← (h.mul_left (X p.1)).tsum_mul_right]
      apply tsum_congr
      intro k
      unfold Z
      ring
    _ = ∑' s, Z s := hZZ.tsum_prod.symm
    _ = ∑' k : ℕ, ∑' p : ℕ × ℕ, Z (p,k) := by
      have hS : Summable (fun s : ℕ × (ℕ × ℕ) => Z (s.2,s.1)) := hZZ.prod_symm
      rw [← hS.tsum_prod]
      exact ((Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq Z).symm
    _ = _ := by
      apply tsum_congr
      intro k
      have h1 : Summable (fun i => X i * C i k) :=
        summable_of_finite_support ((functionSupport_geometricLowerInverse_col (a := a) m k).subset
          (fun _ h => fun e => h (by simp [C,e])))
      have h2 : Summable (fun j => Y j * C j k) :=
        summable_of_finite_support ((functionSupport_geometricLowerInverse_col (a := a) m k).subset
          (fun _ h => fun e => h (by simp [C,e])))
      change (∑' q : ℕ × ℕ, (X q.1 * C q.1 k) * (Y q.2 * C q.2 k)) = _
      rw [← h1.tsum_mul_tsum h2 (hZZ.prod_symm.prod_factor k),
        tsum_geometricLowerInverse_mul_eq_wave, tsum_geometricLowerInverse_mul_eq_wave]

end

end SixVertexJams.SchurProcess
