import SixVertexJams.FourFunctions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace SixVertexJams.SparseWall

/-!
For Lemma 5.6 with the wall factors from Section 2.2, take the ice point
`a = b = c = 1`, length `4m`, speed `v = 1`, and endpoints `0` and `4m`.
The only active ordering and contact time is `2m`. Its upper-wall height is
`4m + 1`, whereas the staggered factor reads the preceding height `0`.
Every positive-weight path then has height zero at the midpoint.
-/

/-- Finite path arrays with the range containing every possible bridge path. -/
abbrev Path (m : ℕ) := Fin (4 * m + 1) → Fin (4 * m + 1)

/-- The singleton active time of the upper wall in the example. -/
def middle (m : ℕ) : Fin (4 * m + 1) := ⟨2 * m, by omega⟩

private theorem indicator_nonneg (P : Prop) [Decidable P] :
    0 ≤ (if P then (1 : ℝ) else 0) := by
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem iceStep_eq (a b : ℤ) :
    RowBridge.stepPair 1 1 a b = if a ≤ b then 1 else 0 := by
  rcases lt_trichotomy a b with h | h | h
  · simp [RowBridge.stepPair, h, h.le]
  · subst b
    simp [RowBridge.stepPair]
  · simp [RowBridge.stepPair, not_lt_of_ge h.le, ne_of_gt h, not_le_of_gt h]

private theorem iceContact_eq (a : ℕ) :
    RowBridge.contactPair 1 (a : ℤ) 0 = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · simp [ha, RowBridge.contactPair]
  · have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    simp [RowBridge.contactPair, ha, not_lt_of_ge ha'.le]

/-- The unnormalized scalar row-bridge weight with the singleton active upper
wall. The use of row weights in place of tilted steps is as in (2.3). -/
noncomputable def weight (m : ℕ) (x : Path m) : ℝ :=
  (if x 0 = 0 ∧ x (Fin.last (4 * m)) = Fin.last (4 * m) then 1 else 0) *
    (∏ t : Fin (4 * m), RowBridge.stepPair 1 1 (x t.castSucc).val (x t.succ).val) *
    (if ((x (middle m)).val : ℤ) < ((4 * m + 1 : ℕ) : ℤ) then 1 else 0) *
    RowBridge.contactPair 1 (x (middle m)).val 0

private theorem weight_nonneg (m : ℕ) (x : Path m) : 0 ≤ weight m x := by
  simp only [weight, iceStep_eq, iceContact_eq]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (indicator_nonneg _)
      (Finset.prod_nonneg fun _ _ => indicator_nonneg _)) (indicator_nonneg _))
    (indicator_nonneg _)

private def jumpAtEnd (m : ℕ) : Path m := fun t =>
  if t = Fin.last (4 * m) then Fin.last (4 * m) else 0

private theorem jumpAtEnd_weight {m : ℕ} (hm : 0 < m) : weight m (jumpAtEnd m) = 1 := by
  have hStart : (0 : Fin (4 * m + 1)) ≠ Fin.last (4 * m) := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 4 * m at hh
    omega
  have hMiddle : middle m ≠ Fin.last (4 * m) := by
    intro h
    have hh := congrArg Fin.val h
    change 2 * m = 4 * m at hh
    omega
  have hStep (t : Fin (4 * m)) :
      ((jumpAtEnd m t.castSucc).val : ℤ) ≤ (jumpAtEnd m t.succ).val := by
    have ht : t.castSucc ≠ Fin.last (4 * m) := by
      intro h
      have hh := congrArg Fin.val h
      change t.val = 4 * m at hh
      exact (Nat.ne_of_lt t.isLt) hh
    rw [jumpAtEnd, if_neg ht]
    exact_mod_cast Nat.zero_le (jumpAtEnd m t.succ).val
  have hProd : (∏ t : Fin (4 * m), RowBridge.stepPair 1 1
      (jumpAtEnd m t.castSucc).val (jumpAtEnd m t.succ).val) = 1 := by
    refine Finset.prod_eq_one fun t _ => ?_
    rw [iceStep_eq, if_pos (hStep t)]
  have hWall : (0 : ℤ) < 4 * (m : ℤ) + 1 := by positivity
  rw [weight, hProd]
  simp [jumpAtEnd, hStart, hMiddle, hWall, RowBridge.contactPair]

/-- The bridge can be normalized even under the staggered wall restriction. -/
theorem partition_pos {m : ℕ} (hm : 0 < m) : 0 < ∑ x : Path m, weight m x := by
  have h := Finset.single_le_sum (f := weight m) (fun x _ => weight_nonneg m x)
    (Finset.mem_univ (jumpAtEnd m))
  rw [jumpAtEnd_weight hm] at h
  exact zero_lt_one.trans_le h

/-- The upper contact at the active time constrains the midpoint to zero. -/
theorem middle_eq_zero_of_weight_pos {m : ℕ} {x : Path m} (hx : 0 < weight m x) :
    x (middle m) = 0 := by
  by_contra h
  have h' : (x (middle m)).val ≠ 0 := fun he => h (Fin.ext he)
  simp [weight, iceContact_eq, h'] at hx

/-- The value of `H₋` in the PDF uses the upper wall at the active ordering time. -/
noncomputable def printedLowerHeight (m : ℕ) : ℝ :=
  min 0 (min (((4 * m : ℕ) : ℝ) - ((4 * m : ℕ) : ℝ))
    (((4 * m + 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ)))

theorem printedLowerHeight_eq_zero (m : ℕ) : printedLowerHeight m = 0 := by
  have h : (0 : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith
  rw [printedLowerHeight, sub_self, min_eq_left h, min_self]

/-- The corrected reference height also includes the index accessed by the
staggered factor. In the example this is the height at row `2m − 1`. -/
noncomputable def correctedLowerHeight (m : ℕ) : ℝ :=
  min (printedLowerHeight m) (0 - ((2 * m - 1 : ℕ) : ℝ))

theorem correctedLowerHeight_eq (m : ℕ) :
    correctedLowerHeight m = -((2 * m - 1 : ℕ) : ℝ) := by
  have h : (0 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by positivity
  rw [correctedLowerHeight, printedLowerHeight_eq_zero, zero_sub, min_eq_right (neg_nonpos.mpr h)]

private def referencedIndices (ordering staggered : Finset ℕ) : Finset ℕ :=
  ordering ∪ ((staggered.filter fun s => 0 < s).image fun s => s - 1)

private noncomputable def referenceHeights (start finish v : ℝ) (g : ℕ → ℝ)
    (ordering staggered : Finset ℕ) : Finset ℝ := by
  classical
  exact insert start (insert finish ((referencedIndices ordering staggered).image fun s => g s - v * s))

private theorem referenceHeights_nonempty (start finish v : ℝ) (g : ℕ → ℝ)
    (ordering staggered : Finset ℕ) : (referenceHeights start finish v g ordering staggered).Nonempty := by
  classical
  exact ⟨start, by simp [referenceHeights]⟩

/-- The corrected lower reference height, with the two endpoint heights
already centered. It includes every upper-wall height read by either factor. -/
noncomputable def correctedWallReferenceHeight (start finish v : ℝ) (g : ℕ → ℝ)
    (ordering staggered : Finset ℕ) : ℝ :=
  (referenceHeights start finish v g ordering staggered).min'
    (referenceHeights_nonempty start finish v g ordering staggered)

private theorem correctedWallReferenceHeight_le_index {start finish v : ℝ} {g : ℕ → ℝ}
    {ordering staggered : Finset ℕ} {s : ℕ} (hs : s ∈ referencedIndices ordering staggered) :
    correctedWallReferenceHeight start finish v g ordering staggered ≤ g s - v * s := by
  classical
  unfold correctedWallReferenceHeight
  apply Finset.min'_le
  unfold referenceHeights
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))

/-- The corrected reference height compares to the wall at the row used by
each active factor, including the preceding wall row for contacts. -/
theorem correctedWallReferenceHeight_le_factors (start finish v : ℝ) (g : ℕ → ℝ)
    (ordering staggered : Finset ℕ) :
    (∀ s ∈ ordering, correctedWallReferenceHeight start finish v g ordering staggered ≤ g s - v * s) ∧
    (∀ s ∈ staggered, 0 < s → correctedWallReferenceHeight start finish v g ordering staggered ≤
      g (s - 1) - v * (s - 1 : ℕ)) := by
  constructor
  · intro s hs
    exact correctedWallReferenceHeight_le_index (Finset.mem_union_left _ hs)
  · intro s hs hpos
    exact correctedWallReferenceHeight_le_index
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, hpos⟩)))

/-- An affine boundary whose offset is below the corrected reference height
lies below the upper-wall values used by both types of factors. -/
theorem affine_le_activeUpperWall {start finish v offset : ℝ} {g : ℕ → ℝ}
    {ordering staggered : Finset ℕ}
    (hoffset : offset ≤ correctedWallReferenceHeight start finish v g ordering staggered) :
    (∀ s ∈ ordering, offset + v * s ≤ g s) ∧
    (∀ s ∈ staggered, 0 < s → offset + v * (s - 1 : ℕ) ≤ g (s - 1)) := by
  obtain ⟨hOrder, hContact⟩ := correctedWallReferenceHeight_le_factors start finish v g ordering staggered
  constructor
  · intro s hs
    exact le_sub_iff_add_le.mp (hoffset.trans (hOrder s hs))
  · intro s hs hpos
    exact le_sub_iff_add_le.mp (hoffset.trans (hContact s hs hpos))

/-- The lower event in Lemma 5.6 at `u = m`. -/
def lowerTail (m : ℕ) (x : Path m) : Prop :=
  ∃ t : Fin (4 * m + 1), ((x t).val : ℝ) - (t.val : ℝ) < printedLowerHeight m - (m : ℝ)

private theorem lowerTail_of_weight_pos {m : ℕ} (hm : 0 < m) {x : Path m} (hx : 0 < weight m x) :
    lowerTail m x := by
  refine ⟨middle m, ?_⟩
  rw [middle_eq_zero_of_weight_pos hx, printedLowerHeight_eq_zero]
  change ((0 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ) < 0 - (m : ℝ)
  simp only [Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
  have hmReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  linarith

/-- Probability of the lower-tail event for this concrete finite bridge law. -/
noncomputable def lowerTailProbability (m : ℕ) : ℝ := by
  classical
  exact (∑ x ∈ Finset.univ.filter (lowerTail m), weight m x) / (∑ x : Path m, weight m x)

theorem lowerTailProbability_eq_one {m : ℕ} (hm : 0 < m) : lowerTailProbability m = 1 := by
  classical
  rw [lowerTailProbability, Finset.sum_filter]
  have hsum : (∑ x : Path m, if lowerTail m x then weight m x else 0) =
      ∑ x : Path m, weight m x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < weight m x
    · rw [if_pos (lowerTail_of_weight_pos hm hx)]
    · have hz : weight m x = 0 := le_antisymm (le_of_not_gt hx) (weight_nonneg m x)
      simp [hz]
  rw [hsum, div_self (ne_of_gt (partition_pos hm))]

/-- The exponent in Lemma 5.6 for length `4m` and deviation `m`. -/
noncomputable def printedExponent (m : ℕ) : ℝ :=
  min ((m : ℝ) ^ 2 / ((4 * m : ℕ) : ℝ)) (m : ℝ)

theorem printedExponent_eq {m : ℕ} (hm : 0 < m) : printedExponent m = (m : ℝ) / 4 := by
  have hp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have heq : (m : ℝ) ^ 2 / (4 * (m : ℝ)) = (m : ℝ) / 4 := by
    apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num) hp))).mpr
    ring
  simp only [printedExponent, Nat.cast_mul, Nat.cast_ofNat, heq]
  exact min_eq_left (by linarith)

/-- The lower-tail term alone contradicts the asserted uniform bound of Lemma 5.6. -/
theorem no_uniform_bound : ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ m : ℕ, 0 < m → lowerTailProbability m ≤ C * Real.exp (-c * printedExponent m) := by
  rintro ⟨C, c, hC, hc, hBound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C / c)
  have hPositive : (0 : ℝ) < 4 * C / c := div_pos (mul_pos (by norm_num) hC) hc
  have hmReal := hPositive.trans hm
  have hmNat : 0 < m := by exact_mod_cast hmReal
  have hMul : 4 * C < (m : ℝ) * c := (div_lt_iff₀ hc).mp hm
  have hExp : C < Real.exp (c * ((m : ℝ) / 4)) := by
    refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
    nlinarith only [hMul]
  have hStrict : C * Real.exp (-c * ((m : ℝ) / 4)) < 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hExp
  have h := hBound m hmNat
  rw [lowerTailProbability_eq_one hmNat, printedExponent_eq hmNat] at h
  exact (not_lt_of_ge h) hStrict

end SixVertexJams.SparseWall
