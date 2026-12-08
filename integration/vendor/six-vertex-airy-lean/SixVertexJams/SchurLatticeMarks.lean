import SixVertexJams.SchurLatticeTransfer
import SixVertexJams.SchurProcessBlockDeterminant

/-!
# Marked convolutions on a finite set of lattice observations
-/

namespace SixVertexJams.SchurProcess

open Matrix
open scoped Classical

noncomputable section

def latticeIdentity : LatticeTransfer where
  value x y := if y = x then 1 else 0
  nonneg x y := by split_ifs <;> norm_num
  rowSummable x := (hasSum_ite_eq x (1 : ℝ)).summable
  bound := 1
  bound_nonneg := zero_le_one
  rowBound x := by
    rw [tsum_eq_single x]
    · simp
    · intro y hy
      simp [hy]

/-- Unmarked transmission across `d` consecutive time steps. -/
def latticeTransferInterval (P : ℕ → LatticeTransfer) : ℕ → ℕ → LatticeTransfer
  | _, 0 => latticeIdentity
  | s, n + 1 => (P s).compose (latticeTransferInterval P (s + 1) n)

/-- Multiply by `1+t` on each visited marked site, with `t=-1`
encoding exclusion. -/
def latticeMarkedSteps (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ)) (t : ℝ)
    (ht : -1 ≤ t) (s : ℕ) : LatticeTransfer :=
  (P s).mark (fun y => if (s + 1, y) ∈ S then 1 + t else 1)
    (fun y => by
      change 0 ≤ (if (s+1,y) ∈ S then 1+t else 1)
      split_ifs <;> linarith) (1 + max t 0)
    (fun y => by
      change (if (s+1,y) ∈ S then 1+t else 1) ≤ 1 + max t 0
      split_ifs <;> linarith [le_max_left t (0 : ℝ), le_max_right t (0 : ℝ)])

private theorem marked_step_summand (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ))
    (t : ℝ) (ht : -1 ≤ t) (s : ℕ) (x y : ℤ) :
    latticeMarkedSteps P S t ht s x y = P s x y + if (s + 1, y) ∈ S then P s x y * t else 0 := by
  change P s x y * (if (s + 1, y) ∈ S then 1 + t else 1) =
    P s x y + if (s + 1, y) ∈ S then P s x y * t else 0
  split_ifs <;> ring

private theorem sum_latticeMarked_first_layer (A B : LatticeTransfer) (S : Finset (ℕ × ℤ))
    (k : ℕ) (t : ℝ) (x z : ℤ) :
    ∑' y, (if (k, y) ∈ S then A x y * t * B y z else 0) =
      ∑ q ∈ S, if q.1 = k then A x q.2 * t * B q.2 z else 0 := by
  have hExpr (y : ℤ) : (if (k, y) ∈ S then A x y * t * B y z else 0) =
      ∑ q ∈ S, if q = (k,y) then A x q.2 * t * B q.2 z else 0 := by
    by_cases h : (k,y) ∈ S
    · rw [if_pos h, Finset.sum_eq_single_of_mem (k,y) h]
      · simp
      · intro q _ hq
        simp [hq]
    · rw [if_neg h, Finset.sum_eq_zero]
      intro _ hq
      simp [show ¬ _ = (k,y) from fun e => h (e ▸ hq)]
  simp_rw [hExpr]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro q _
    rw [tsum_eq_single q.2]
    · by_cases hq : q.1 = k
      · have hj : q = (k, q.2) := Prod.ext hq rfl
        simp only [if_pos hq, if_pos hj]
      · have hj : q ≠ (k, q.2) := fun e => hq (congrArg Prod.fst e)
        simp only [if_neg hq, if_neg hj]
    · intro y hy
      have hj : q ≠ (k,y) := fun e => hy (congrArg Prod.snd e).symm
      simp [hj]
  · intro q _
    apply (hasSum_ite_eq q.2 (if q.1 = k then A x q.2 * t * B q.2 z else 0)).summable.congr
    intro y
    by_cases hy : y = q.2
    · subst y
      simp [Prod.ext_iff]
    · have hj : q ≠ (k,y) := fun e => hy (congrArg Prod.snd e).symm
      simp [hy, hj]

/-- Decompose a marked transmission by the earliest marked site at which
one selects the perturbation term. The rest of the transmission remains
marked. -/
theorem latticeTransferInterval_marked (P : ℕ → LatticeTransfer) (S : Finset (ℕ × ℤ))
    (t : ℝ) (ht : -1 ≤ t) (s d : ℕ) (x z : ℤ) :
    latticeTransferInterval (latticeMarkedSteps P S t ht) s d x z =
      latticeTransferInterval P s d x z +
      ∑ q ∈ S, if s < q.1 ∧ q.1 ≤ s+d then
        latticeTransferInterval P s (q.1-s) x q.2 * t *
          latticeTransferInterval (latticeMarkedSteps P S t ht) q.1 (s+d-q.1) q.2 z else 0 := by
  induction d generalizing s x with
  | zero => simp [latticeTransferInterval, show ∀ j : ℕ, ¬ (s < j ∧ j ≤ s) by omega]
  | succ d ih =>
    let P' := latticeMarkedSteps P S t ht
    let B := latticeTransferInterval P' (s+1) d
    let B₀ := latticeTransferInterval P (s+1) d
    let A := P s
    let W (q : ℕ × ℤ) := latticeTransferInterval P' q.1 ((s+1)+d-q.1) q.2 z
    let F (q : ℕ × ℤ) (y : ℤ) :=
      if s+1 < q.1 ∧ q.1 ≤ (s+1)+d then
        latticeTransferInterval P (s+1) (q.1-(s+1)) y q.2 * t * W q else 0
    have hB (y : ℤ) : B y z = B₀ y z + ∑ q ∈ S, F q y := ih (s + 1) y
    have hAB : Summable (fun y => A x y * B y z) := A.summable_pair_product B x z
    have hAB₀ : Summable (fun y => A x y * B₀ y z) := A.summable_pair_product B₀ x z
    have hAF (q : ℕ × ℤ) :
        Summable (fun y => A x y * F q y) := by
      classical
      by_cases hq : s + 1 < q.1 ∧ q.1 ≤ (s+1)+d
      · have hsum := A.summable_pair_product
          (latticeTransferInterval P (s+1) (q.1-(s+1))) x q.2
        simp only [F, if_pos hq]
        exact (hsum.mul_right (t * W q)).congr fun y => by ring
      · simpa only [F, if_neg hq, mul_zero] using (summable_zero : Summable (fun _ : ℤ => (0 : ℝ)))
    have hAfirst : Summable (fun y =>
        if (s+1,y) ∈ S then A x y * t * B y z else 0) := by
      have hzero : ∀ y, (s+1,y) ∉ S → (if (s+1,y) ∈ S then A x y * t * B y z else 0) = 0 :=
        fun _ hy => if_neg hy
      let e : ℤ ↪ ℕ × ℤ := ⟨fun y => (s+1,y), fun _ _ e => congrArg Prod.snd e⟩
      exact summable_of_finite_support
        (((S.finite_toSet.preimage e.injective.injOn)).subset (fun y hy => by
          by_contra h
          exact hy (hzero y h)))
    have hStep (y : ℤ) : P' s x y * B y z =
      A x y * B y z + if (s+1,y) ∈ S then A x y * t * B y z else 0 := by
      rw [show P' s x y = _ from marked_step_summand P S t ht s x y]
      split_ifs <;> ring
    have hConv :
        (∑' y, A x y * B y z) =
          (∑' y, A x y * B₀ y z) +
          ∑ q ∈ S, if s+1 < q.1 ∧ q.1 ≤ (s+1)+d then
            latticeTransferInterval P s (q.1-s) x q.2 * t * W q else 0 := by
      simp_rw [hB, mul_add, Finset.mul_sum]
      rw [hAB₀.tsum_add (summable_sum (s := S) (fun q _ => hAF q)), Summable.tsum_finsetSum]
      · congr 1
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : s+1 < q.1 ∧ q.1 ≤ (s+1)+d
        · have hd : q.1 - s = (q.1 - (s+1)) + 1 := by omega
          rw [if_pos hq, hd, latticeTransferInterval, LatticeTransfer.compose_apply]
          simp only [F, if_pos hq, ← mul_assoc]
          rw [← (A.summable_pair_product _ x q.2).tsum_mul_right t]
          exact (Summable.tsum_mul_right (W q) ((A.summable_pair_product _ x q.2).mul_right t))
        · simp [F, hq]
      · exact fun q _ => hAF q
    change (∑' y, P' s x y * B y z) = _
    simp_rw [hStep]
    rw [hAB.tsum_add hAfirst, hConv, sum_latticeMarked_first_layer, add_assoc, ← Finset.sum_add_distrib]
    change (∑' y, A x y * B₀ y z) + _ = (∑' y, A x y * B₀ y z) + _
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    have hEnd : s + (d+1) = s+1+d := by omega
    simp only [hEnd]
    by_cases hq : q.1 = s+1
    · have hgt : s < q.1 ∧ q.1 ≤ s+1+d := by omega
      have hnot : ¬ (s+1 < q.1 ∧ q.1 ≤ s+1+d) := by omega
      have hd : q.1 - s = 1 := by omega
      rw [if_neg hnot, if_pos hq, if_pos hgt, zero_add, hd, latticeTransferInterval]
      have hW : W q = B q.2 z := by
        dsimp only [W, B]
        congr 2
        all_goals omega
      rw [← hW, LatticeTransfer.compose_apply]
      have hId : ∑' y, P s x y * latticeIdentity y q.2 = P s x q.2 := by
        rw [tsum_eq_single q.2]
        · simp [latticeIdentity]
        · intro y hy
          have hne : q.2 ≠ y := Ne.symm hy
          simp [latticeIdentity, hne]
      change _ = (∑' y, P s x y * latticeIdentity y q.2) * t * W q
      rw [hId]
    · have he : (s+1 < q.1 ∧ q.1 ≤ s+1+d) ↔ (s < q.1 ∧ q.1 ≤ s+1+d) := by omega
      rw [if_neg hq, add_zero]
      simpa only [W] using if_congr he (rfl : _ = _) (rfl : (0 : ℝ) = 0)

end

end SixVertexJams.SchurProcess
