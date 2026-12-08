import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian midpoint parameters in Section 5.5

A positive translation of a prefix of the terminal heights increases just
one terminal gap. Matching the terminal gaps one at a time gives the
finite induction used in Lemma 5.13.
-/

namespace AggarwalHuang

/-- The consecutive gaps of a vector listed from top to bottom. -/
def endpointGap {m : ℕ} (v : Fin (m + 1) → ℝ) (j : Fin m) : ℝ :=
  v j.castSucc - v j.succ

/-- Translate the top ranks down to and including rank `j`. -/
def translateEndpointPrefix {m : ℕ} (v : Fin (m + 1) → ℝ)
    (j : Fin m) (d : ℝ) (i : Fin (m + 1)) : ℝ :=
  if i.val ≤ j.val then v i + d else v i

theorem endpointGap_translateEndpointPrefix {m : ℕ} (v : Fin (m + 1) → ℝ)
    (j k : Fin m) (d : ℝ) :
    endpointGap (translateEndpointPrefix v k d) j =
      endpointGap v j + if j = k then d else 0 := by
  by_cases hjk : j = k
  · subst k
    simp [endpointGap, translateEndpointPrefix]
    ring
  · have hval : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hLt | hGt
    · simp [endpointGap, translateEndpointPrefix, Fin.coe_castSucc,
        Fin.val_succ, hLt.le, Nat.succ_le_of_lt hLt, hjk]
    · simp [endpointGap, translateEndpointPrefix, Fin.coe_castSucc,
        Fin.val_succ, not_le_of_gt hGt, hjk,
        show ¬j.val + 1 ≤ k.val by omega]

theorem translateEndpointPrefix_last {m : ℕ} (v : Fin (m + 1) → ℝ) (j : Fin m) (d : ℝ) :
    translateEndpointPrefix v j d (Fin.last m) = v (Fin.last m) := by
  simp [translateEndpointPrefix, not_le_of_gt j.isLt]

theorem endpoint_eq_of_gap_eq {m : ℕ} {v w : Fin (m + 1) → ℝ}
    (hLast : v (Fin.last m) = w (Fin.last m))
    (hGap : ∀ j, endpointGap v j = endpointGap w j) : v = w := by
  funext i
  induction i using Fin.reverseInduction with
  | last => exact hLast
  | cast j h =>
    have hEq := hGap j
    unfold endpointGap at hEq
    linarith

/-- If the target gaps are all larger and the bottom endpoints agree,
the target vector is obtained by nonnegative prefix translations. The
intermediate gap vectors stay between the given ones. -/
theorem exists_endpoint_prefix_chain {m : ℕ} {v w : Fin (m + 1) → ℝ}
    (hLast : v (Fin.last m) = w (Fin.last m))
    (hGap : ∀ j, endpointGap v j ≤ endpointGap w j) :
    ∃ z : ℕ → Fin (m + 1) → ℝ, z 0 = v ∧ z m = w ∧
      (∀ j : Fin m, z (j.val+1) = translateEndpointPrefix (z j.val) j
        (endpointGap w j - endpointGap v j)) ∧
      ∀ n j, endpointGap v j ≤ endpointGap (z n) j ∧ endpointGap (z n) j ≤ endpointGap w j := by
  let z : ℕ → Fin (m + 1) → ℝ := Nat.rec v fun n z =>
    if hn : n < m then translateEndpointPrefix z ⟨n, hn⟩
      (endpointGap w ⟨n, hn⟩ - endpointGap v ⟨n, hn⟩)
    else z
  have hZSucc (n : ℕ) : z (n+1) =
      (if hn : n < m then translateEndpointPrefix (z n) ⟨n, hn⟩
        (endpointGap w ⟨n, hn⟩ - endpointGap v ⟨n, hn⟩)
      else z n) := rfl
  have hZLast (n : ℕ) : z n (Fin.last m) = v (Fin.last m) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hZSucc]
      split
      · rw [translateEndpointPrefix_last, ih]
      · exact ih
  have hZGap (n : ℕ) (j : Fin m) :
      endpointGap (z n) j = if j.val < n then endpointGap w j else endpointGap v j := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [hZSucc]
      split
      · rename_i hn
        rw [endpointGap_translateEndpointPrefix, ih]
        by_cases heq : j = ⟨n, hn⟩
        · subst j
          simp
        · have hc : (j.val < n + 1) ↔ (j.val < n) := by
            have hne : j.val ≠ n := fun h => heq (Fin.ext h)
            omega
          simp [heq, hc]
      · rename_i hn
        have hj : j.val < n := by have := j.isLt; omega
        exact ih.trans (by simp [hj, hj.trans (Nat.lt_succ_self _)])
  refine ⟨z, rfl, endpoint_eq_of_gap_eq ((hZLast m).trans hLast)
    (fun j => by simp [hZGap, j.isLt]), ?_, ?_⟩
  · intro j
    rw [hZSucc, dif_pos j.isLt]
  · intro n j
    rw [hZGap]
    split
    · exact ⟨hGap j, le_rfl⟩
    · exact ⟨le_rfl, hGap j⟩

/-- Completing the square identifies the mean of the two-step Gaussian
bridge at its midpoint. -/
theorem gaussian_twoStep_midpoint_factor (u v x : ℝ) :
    Real.exp (-(x - u) ^ 2 / 2) * Real.exp (-(v - x) ^ 2 / 2) =
      Real.exp (-(v - u) ^ 2 / 4) * Real.exp (-(x - (u + v) / 2) ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Changing the right endpoint by `d` on a prefix increases its means
at the midpoint by `d/2` on exactly that prefix. -/
theorem gaussian_mean_translateEndpointPrefix {m : ℕ} (u v : Fin (m+1) → ℝ)
    (j : Fin m) (d : ℝ) :
    (fun i => (u i + translateEndpointPrefix v j d i) / 2) =
      translateEndpointPrefix (fun i => (u i + v i) / 2) j (d / 2) := by
  funext i
  unfold translateEndpointPrefix
  split_ifs <;> ring

end AggarwalHuang
