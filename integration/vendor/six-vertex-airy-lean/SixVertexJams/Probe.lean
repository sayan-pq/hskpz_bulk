import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite rejection threshold

Arithmetic used in Section 2.3 of Liao and Zhang. Rows are indexed from
zero here, so row `i` in the Lean model corresponds to row `i + 1`
in the paper. `walk i` gives the displacement at entry to that row.

The two hypotheses of `accepted_iff_lt_rejectionOffset` state the
geometric part of Proposition 2.5 separately. They must come from the
edge and contact analysis of the probe.
-/

namespace SixVertexJams.Probe

open scoped BigOperators

/-- The entry column of the probe at offset `offset`. -/
def entryColumn (width offset walk : ℤ) : ℤ :=
  width - offset + walk

/-- Equation (2.9) for a nonempty row set. -/
def firstContactOffset {n : ℕ} (width : ℤ) (path walk : Fin (n + 1) → ℤ) : ℤ :=
  (Finset.univ.image fun i => width - path i + walk i).min'
    (Finset.Nonempty.image Finset.univ_nonempty _)

theorem firstContactOffset_le_row {n : ℕ} (width : ℤ)
    (path walk : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    firstContactOffset width path walk ≤ width - path i + walk i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem firstContactOffset_attained {n : ℕ} (width : ℤ)
    (path walk : Fin (n + 1) → ℤ) :
    ∃ i : Fin (n + 1), firstContactOffset width path walk = width - path i + walk i := by
  have h := Finset.min'_mem
    (Finset.univ.image fun i : Fin (n + 1) => width - path i + walk i)
    (Finset.Nonempty.image Finset.univ_nonempty _)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact ⟨i, hi.symm⟩

theorem firstContactOffset_bounds {n : ℕ} (width : ℤ)
    (path walk : Fin (n + 1) → ℤ) (hPath : ∀ i, path i ≤ width)
    (hWalk : ∀ i, 0 ≤ walk i) (hFirst : 1 ≤ path 0) (hStart : walk 0 = 0) :
    0 ≤ firstContactOffset width path walk ∧ firstContactOffset width path walk ≤ width - 1 := by
  obtain ⟨i, hi⟩ := firstContactOffset_attained width path walk
  have h0 := firstContactOffset_le_row width path walk 0
  constructor
  · rw [hi]
    linarith [hPath i, hWalk i]
  · linarith

/-- A probe at an offset strictly below (2.9) enters every row to the right
of the outermost path's exit column. -/
theorem lt_firstContactOffset_iff {n : ℕ} (width offset : ℤ)
    (path walk : Fin (n + 1) → ℤ) :
    offset < firstContactOffset width path walk ↔
      ∀ i, path i < entryColumn width offset (walk i) := by
  constructor
  · intro h i
    have hi := firstContactOffset_le_row width path walk i
    unfold entryColumn
    linarith
  · intro h
    obtain ⟨i, hi⟩ := firstContactOffset_attained width path walk
    have hRow := h i
    unfold entryColumn at hRow
    linarith

/-- A probe at an offset larger than (2.9) enters some row strictly left
of the outermost path's exit column. -/
theorem firstContactOffset_lt_iff {n : ℕ} (width offset : ℤ)
    (path walk : Fin (n + 1) → ℤ) :
    firstContactOffset width path walk < offset ↔
      ∃ i, entryColumn width offset (walk i) < path i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := firstContactOffset_attained width path walk
    refine ⟨i, ?_⟩
    unfold entryColumn
    linarith
  · rintro ⟨i, hi⟩
    have hMin := firstContactOffset_le_row width path walk i
    unfold entryColumn at hi
    linarith

/-- At the first row where the entry column is strictly left of the path's
exit, the probe has either entered at the bottom row or is at or to the
right of the path's exit in the preceding row. -/
theorem first_violation {n : ℕ} (width offset : ℤ)
    (path walk : Fin (n + 1) → ℤ) (hWalk : Monotone walk)
    (h : firstContactOffset width path walk < offset) :
    ∃ i : Fin (n + 1), entryColumn width offset (walk i) < path i ∧
      (∀ j < i, path j ≤ entryColumn width offset (walk j)) ∧
      (∀ j < i, path j ≤ entryColumn width offset (walk i)) := by
  let bad := Finset.univ.filter fun i : Fin (n + 1) =>
    entryColumn width offset (walk i) < path i
  obtain ⟨i, hi⟩ := (firstContactOffset_lt_iff width offset path walk).mp h
  have hBad : bad.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let first := bad.min' hBad
  have hFirst : entryColumn width offset (walk first) < path first :=
    (Finset.mem_filter.mp (Finset.min'_mem bad hBad)).2
  have hPrev : ∀ j < first, path j ≤ entryColumn width offset (walk j) := by
    intro j hj
    by_contra! hCross
    have hjBad : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCross⟩
    exact (not_le_of_gt hj) (Finset.min'_le _ _ hjBad)
  refine ⟨first, hFirst, hPrev, ?_⟩
  intro j hj
  exact (hPrev j hj).trans (add_le_add_right (hWalk hj.le) (width - offset))

/-- Once all offsets away from first contact are settled, the only
remaining decision is the accept/reject test at first contact. -/
noncomputable def rejectionOffset (d₀ : ℕ) (accept : ℕ → Prop) : ℕ := by
  classical
  exact if accept d₀ then d₀ + 1 else d₀

theorem rejectionOffset_bounds (d₀ : ℕ) (accept : ℕ → Prop) :
    d₀ ≤ rejectionOffset d₀ accept ∧ rejectionOffset d₀ accept ≤ d₀ + 1 := by
  classical
  unfold rejectionOffset
  split <;> omega

theorem accepted_iff_lt_rejectionOffset (d₀ : ℕ) (accept : ℕ → Prop)
    (hLower : ∀ l < d₀, accept l) (hUpper : ∀ l, d₀ < l → ¬ accept l) (l : ℕ) :
    accept l ↔ l < rejectionOffset d₀ accept := by
  classical
  rcases lt_trichotomy l d₀ with hl | heq | hl
  · exact iff_of_true (hLower l hl) (hl.trans_le (rejectionOffset_bounds d₀ accept).1)
  · subst l
    by_cases h : accept d₀ <;> simp [rejectionOffset, h]
  · have hNotlt : ¬ l < rejectionOffset d₀ accept := by
      have hMax := (rejectionOffset_bounds d₀ accept).2
      omega
    exact iff_of_false (hUpper l hl) hNotlt

/-- Pointwise telescoping identity underlying (2.12). Its expectation
replaces the indicator of `l < d` with the tail probability. -/
theorem power_eq_tail_sum (q : ℝ) (d n : ℕ) (hd : d ≤ n) :
    q ^ d = 1 - (1 - q) * ∑ l ∈ Finset.range n, (if l < d then q ^ l else 0) := by
  induction n generalizing d with
  | zero =>
      have h : d = 0 := by omega
      simp [h]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases h : n < d
      · have heq : d = n + 1 := by omega
        subst d
        have hsum : (∑ l ∈ Finset.range n, (if l < n + 1 then q ^ l else 0)) =
            ∑ l ∈ Finset.range n, (if l < n then q ^ l else 0) := by
          apply Finset.sum_congr rfl
          intro l hl
          have hln : l < n := Finset.mem_range.mp hl
          simp [hln, hln.trans (Nat.lt_succ_self n)]
        rw [hsum, if_pos (Nat.lt_succ_self n), pow_succ, mul_add, ← sub_sub,
          ← ih n le_rfl]
        ring
      · rw [if_neg h, add_zero]
        exact ih d (Nat.le_of_not_gt h)

/-- Equation (2.12) on a finite probability space with masses `p`.
The summands in parentheses are the tail probabilities of `d`. -/
theorem finite_tail_transform {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∑ ω, p ω = 1) (d : Ω → ℕ) (n : ℕ)
    (hd : ∀ ω, d ω ≤ n) (q : ℝ) :
    (∑ ω, p ω * q ^ d ω) =
      1 - (1 - q) * ∑ l ∈ Finset.range n, q ^ l * ∑ ω, (if l < d ω then p ω else 0) := by
  classical
  calc
    (∑ ω, p ω * q ^ d ω)
      = ∑ ω, (p ω - (1 - q) * ∑ l ∈ Finset.range n,
          q ^ l * (if l < d ω then p ω else 0)) := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [power_eq_tail_sum q (d ω) n (hd ω), mul_sub, mul_one, mul_left_comm,
          Finset.mul_sum]
        congr 2
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> ring
    _ = 1 - (1 - q) * ∑ l ∈ Finset.range n, q ^ l * ∑ ω, (if l < d ω then p ω else 0) := by
        rw [Finset.sum_sub_distrib, hp, ← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]

/-- Pointwise version of the positive-parameter bound in Lemma 2.6(i). -/
theorem exponential_bounds_pos (k : ℝ) (hk : 0 ≤ k) {d₀ d : ℕ}
    (h₀ : d₀ ≤ d) (h₁ : d ≤ d₀ + 1) :
    Real.exp (-k) * Real.exp (-k * (d₀ : ℝ)) ≤ Real.exp (-k * (d : ℝ)) ∧
      Real.exp (-k * (d : ℝ)) ≤ Real.exp (-k * (d₀ : ℝ)) := by
  have h₀' : (d₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast h₀
  have h₁' : (d : ℝ) ≤ (d₀ : ℝ) + 1 := by exact_mod_cast h₁
  constructor
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr h₁')]
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hk (sub_nonneg.mpr h₀')]

/-- Pointwise version of the negative-parameter bound in Lemma 2.6(i). -/
theorem exponential_bounds_neg (k : ℝ) (hk : k ≤ 0) {d₀ d : ℕ}
    (h₀ : d₀ ≤ d) (h₁ : d ≤ d₀ + 1) :
    Real.exp (-k * (d₀ : ℝ)) ≤ Real.exp (-k * (d : ℝ)) ∧
      Real.exp (-k * (d : ℝ)) ≤ Real.exp (-k) * Real.exp (-k * (d₀ : ℝ)) := by
  have h₀' : (d₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast h₀
  have h₁' : (d : ℝ) ≤ (d₀ : ℝ) + 1 := by exact_mod_cast h₁
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (neg_nonneg.mpr hk) (sub_nonneg.mpr h₀')]
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (neg_nonneg.mpr hk) (sub_nonneg.mpr h₁')]

end SixVertexJams.Probe
