import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Deterministic dyadic interpolation

The clipped interpolation coefficients give the linear path with the
prescribed dyadic increments. Adjacent children yield the same parent
coefficient in their average, and their difference is a disjoint tent.
The associated covariance differs from the minimum by at most a mesh.
-/

namespace SixVertexJams.Brownian

open Set

noncomputable section

def clipUnit (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clipUnit_nonneg (x : ℝ) : 0 ≤ clipUnit x :=
  le_min zero_le_one (le_max_left _ _)

theorem clipUnit_le_one (x : ℝ) : clipUnit x ≤ 1 := min_le_left _ _

theorem clipUnit_of_nonpos {x : ℝ} (hx : x ≤ 0) : clipUnit x = 0 := by
  simp [clipUnit, max_eq_left hx]

theorem clipUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clipUnit x = 1 := by
  simp only [clipUnit, min_eq_left (hx.trans (le_max_right _ _))]

theorem clipUnit_of_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clipUnit x = x := by
  rw [clipUnit, max_eq_right h0, min_eq_right h1]

theorem clipUnit_mono : Monotone clipUnit :=
  fun _ _ h => min_le_min_left _ (max_le_max_left _ h)

theorem clipUnit_sub_posparts (x : ℝ) :
    clipUnit x = max 0 x - max 0 (x - 1) := by
  by_cases hx : x ≤ 0
  · have h' : x - 1 ≤ 0 := by linarith
    rw [clipUnit_of_nonpos hx, max_eq_left hx, max_eq_left h', sub_self]
  by_cases hx' : x ≤ 1
  · have h0 : 0 ≤ x := (lt_of_not_ge hx).le
    rw [clipUnit_of_unit h0 hx', max_eq_right h0, max_eq_left (sub_nonpos.mpr hx'), sub_zero]
  · have h1 : 1 ≤ x := (lt_of_not_ge hx').le
    rw [clipUnit_of_one_le h1, max_eq_right (zero_le_one.trans h1), max_eq_right (sub_nonneg.mpr h1)]
    ring

theorem clipUnit_children_sum (x : ℝ) :
    clipUnit (2 * x) + clipUnit (2 * x - 1) = 2 * clipUnit x := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [clipUnit_of_nonpos h0, clipUnit_of_nonpos (show 2 * x ≤ 0 by linarith),
      clipUnit_of_nonpos (show 2 * x - 1 ≤ 0 by linarith)]
    ring
  rcases le_or_gt x (1 / 2) with hh | hh
  · rw [clipUnit_of_unit h0.le (by linarith), clipUnit_of_unit (show 0 ≤ 2 * x by linarith)
      (by linarith), clipUnit_of_nonpos (show 2 * x - 1 ≤ 0 by linarith)]
    ring
  rcases le_or_gt x 1 with h1 | h1
  · rw [clipUnit_of_unit h0.le h1, clipUnit_of_one_le (show 1 ≤ 2 * x by linarith),
      clipUnit_of_unit (show 0 ≤ 2 * x - 1 by linarith) (by linarith)]
    ring
  · rw [clipUnit_of_one_le h1.le, clipUnit_of_one_le (show 1 ≤ 2 * x by linarith),
      clipUnit_of_one_le (show 1 ≤ 2 * x - 1 by linarith)]
    ring

def dyadicTent (x : ℝ) : ℝ := clipUnit (2 * x) - clipUnit (2 * x - 1)

theorem dyadicTent_nonneg (x : ℝ) : 0 ≤ dyadicTent x :=
  sub_nonneg.mpr (clipUnit_mono (by linarith))

theorem dyadicTent_le_one (x : ℝ) : dyadicTent x ≤ 1 :=
  (sub_le_self _ (clipUnit_nonneg _)).trans (clipUnit_le_one _)

theorem dyadicTent_nonzero_mem {x : ℝ} (hx : dyadicTent x ≠ 0) : x ∈ Ioo 0 1 := by
  constructor
  · by_contra! hn
    apply hx
    rw [dyadicTent, clipUnit_of_nonpos (show 2 * x ≤ 0 by linarith),
      clipUnit_of_nonpos (show 2 * x - 1 ≤ 0 by linarith), sub_self]
  · by_contra! hn
    apply hx
    rw [dyadicTent, clipUnit_of_one_le (show 1 ≤ 2 * x by linarith),
      clipUnit_of_one_le (show 1 ≤ 2 * x - 1 by linarith), sub_self]

private theorem fin_index_eq_of_unit_window {m : ℕ} {x : ℝ} {k j : Fin m}
    (hk : x - (k : ℕ) ∈ Ioo 0 1) (hj : x - (j : ℕ) ∈ Ioo 0 1) : k = j := by
  apply Fin.ext
  by_contra! h
  rcases lt_or_gt_of_ne h with h' | h'
  · have hk' : (k : ℕ) + 1 ≤ (j : ℕ) := h'
    have hk'' : (k : ℕ) + (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hk'
    linarith [hk.2, hj.1]
  · have hj' : (j : ℕ) + 1 ≤ (k : ℕ) := h'
    have hj'' : (j : ℕ) + (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hj'
    linarith [hk.1, hj.2]

theorem sum_le_one_of_unit_window {m : ℕ} {x : ℝ} {f : Fin m → ℝ}
    (hf : ∀ j, f j ≤ 1) (hs : ∀ j, f j ≠ 0 → x - (j : ℕ) ∈ Ioo 0 1) :
    (∑ j, f j) ≤ 1 := by
  classical
  by_cases he : ∃ j, f j ≠ 0
  · obtain ⟨j, hj⟩ := he
    rw [Finset.sum_eq_single j]
    · exact hf j
    · intro k _ hkj
      by_contra hk
      exact hkj (fin_index_eq_of_unit_window (hs k hk) (hs j hj))
    · simp
  · push_neg at he
    simp [he]

theorem sum_dyadicTent_le_one (m : ℕ) (x : ℝ) :
    (∑ j : Fin m, dyadicTent (x - (j : ℕ))) ≤ 1 :=
  sum_le_one_of_unit_window (fun _ => dyadicTent_le_one _) (fun _ => dyadicTent_nonzero_mem)

theorem clipUnit_sum_range (m : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range m, clipUnit (x - (j : ℝ))) = max 0 x - max 0 (x - (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, clipUnit_sub_posparts]
    push_cast
    rw [show x - (m : ℝ) - 1 = x - ((m : ℝ) + 1) by ring]
    ring

theorem clipUnit_sum_fin {m : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hm : x ≤ m) :
    (∑ j : Fin m, clipUnit (x - (j : ℕ))) = x := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => clipUnit (x - (j : ℝ))), clipUnit_sum_range,
    max_eq_right h0, max_eq_left (sub_nonpos.mpr hm), sub_zero]

theorem clipUnit_covariance_mesh {m : ℕ} {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htm : t ≤ m) :
    0 ≤ s - ∑ j : Fin m, clipUnit (s - (j : ℕ)) * clipUnit (t - (j : ℕ)) ∧
    s - ∑ j : Fin m, clipUnit (s - (j : ℕ)) * clipUnit (t - (j : ℕ)) ≤ 1 := by
  let w := fun j : Fin m => clipUnit (s - (j : ℕ)) * (1 - clipUnit (t - (j : ℕ)))
  have hEq : s - ∑ j : Fin m, clipUnit (s - (j : ℕ)) * clipUnit (t - (j : ℕ)) =
      ∑ j : Fin m, w j := by
    unfold w
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [clipUnit_sum_fin hs0 (hst.trans htm)]
  rw [hEq]
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (clipUnit_nonneg _) (sub_nonneg.mpr (clipUnit_le_one _))), ?_⟩
  apply sum_le_one_of_unit_window (x := s)
  · intro j
    exact (mul_le_mul (clipUnit_le_one _) (show 1 - clipUnit (t - (j : ℕ)) ≤ 1 by
      linarith [clipUnit_nonneg (t - (j : ℕ))]) (sub_nonneg.mpr (clipUnit_le_one _)) zero_le_one).trans_eq
      (one_mul _)
  · intro j hj
    change clipUnit (s - (j : ℕ)) * (1 - clipUnit (t - (j : ℕ))) ≠ 0 at hj
    constructor
    · by_contra! hs
      rw [clipUnit_of_nonpos hs, zero_mul] at hj
      exact hj rfl
    · by_contra! ht
      have h : (1 : ℝ) ≤ t - (j : ℕ) := ht.trans (sub_le_sub_right hst _)
      rw [clipUnit_of_one_le h, sub_self, mul_zero] at hj
      exact hj rfl

/-- Consecutive children of a dyadic position. -/
def dyadicChildren (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  (finProdFinEquiv (m := 2 ^ n) (n := 2)).trans (finCongr (pow_succ 2 n).symm)

theorem dyadicChildren_val (n : ℕ) (k : Fin (2 ^ n)) (j : Fin 2) :
    (dyadicChildren n (k, j) : ℕ) = 2 * (k : ℕ) + (j : ℕ) := by
  change (j : ℕ) + 2 * (k : ℕ) = 2 * (k : ℕ) + (j : ℕ)
  exact Nat.add_comm _ _

end

end SixVertexJams.Brownian
