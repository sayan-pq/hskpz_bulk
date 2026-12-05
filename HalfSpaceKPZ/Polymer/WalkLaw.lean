module

public import HalfSpaceKPZ.Polymer.WalkWeights
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! # Finite laws of the walks used in (2.13) -/

public section

namespace HalfSpaceKPZ.Polymer

inductive WalkKind
  | full
  | killed
  | reflected

/-- The states retained by each walk. -/
abbrev admissiblePosition : WalkKind → ℤ → Prop
  | .full, _ => True
  | .killed, i => 0 < i
  | .reflected, i => 0 ≤ i

instance (kind : WalkKind) (i : ℤ) : Decidable (admissiblePosition kind i) := by
  cases kind <;> infer_instance

/-- The only forced departure is from zero for the reflected walk. -/
abbrev forcedDeparture : WalkKind → ℤ → Prop
  | .full, _ => False
  | .killed, _ => False
  | .reflected, i => i = 0

instance (kind : WalkKind) (i : ℤ) : Decidable (forcedDeparture kind i) := by
  cases kind <;> infer_instance

/-- The mass of the final state, including the length-zero case. -/
@[expose] def terminalMass : WalkKind → ℤ → ℝ
  | .full, _ => 1
  | .killed, i => if 0 < i then 1 else 0
  | .reflected, i => if 0 ≤ i then 1 else 0

/-- The mass assigned to a step. A killed walk loses mass at zero, while a reflected walk
leaves zero in the positive direction with probability one. -/
@[expose] noncomputable def stepMass : WalkKind → ℤ → Bool → ℝ
  | .full, _, _ => 1 / 2
  | .killed, i, b => if 0 < i ∧ 0 < i + (if b then 1 else -1) then 1 / 2 else 0
  | .reflected, i, b => if 0 < i then 1 / 2 else if i = 0 ∧ b = true then 1 else 0

/-- The cylinder mass of a word of `+1` and `-1` increments from `i`. -/
@[expose] noncomputable def wordMass (kind : WalkKind) (i : ℤ) : List Bool → ℝ
  | [] => terminalMass kind i
  | b :: bs => stepMass kind i b * wordMass kind (i + if b then 1 else -1) bs

theorem wordMass_nonneg (kind : WalkKind) (i : ℤ) (word : List Bool) :
    0 ≤ wordMass kind i word := by
  have hterminal (j : ℤ) : 0 ≤ terminalMass kind j := by
    cases kind <;> simp [terminalMass] <;> split_ifs <;> norm_num
  have hstep (j : ℤ) (b : Bool) : 0 ≤ stepMass kind j b := by
    cases kind <;> simp [stepMass] <;> split_ifs <;> norm_num
  induction word generalizing i with
  | nil => exact hterminal i
  | cons b bs ih => exact mul_nonneg (hstep i b) (ih _)

theorem wordMass_full (i : ℤ) (word : List Bool) :
    wordMass .full i word = (1 / 2 : ℝ) ^ word.length := by
  induction word generalizing i with
  | nil => simp [wordMass, terminalMass]
  | cons b bs ih => simp [wordMass, stepMass, ih, pow_succ']

theorem wordMass_killed_of_positive {p : Site} {word : List Bool}
    (hword : ∀ v ∈ vertices p word, 0 < position v) :
    wordMass .killed (position p) word = (1 / 2 : ℝ) ^ word.length := by
  induction word generalizing p with
  | nil =>
    have hp := hword p (start_mem_vertices p [])
    simp [wordMass, terminalMass, hp]
  | cons b bs ih =>
    have hp := hword p (start_mem_vertices p (b :: bs))
    have htail : ∀ v ∈ vertices (step p b) bs, 0 < position v :=
      fun v hv ↦ hword v (List.mem_cons_of_mem _ hv)
    have hnext := htail (step p b) (start_mem_vertices (step p b) bs)
    rw [wordMass, ← position_step, ih htail, stepMass]
    rw [← position_step, ite_eq_left ⟨hp, hnext⟩]
    simp only [List.length_cons, pow_succ']

theorem wordMass_reflected_of_nonneg {p : Site} {word : List Bool}
    (hword : ∀ v ∈ vertices p word, 0 ≤ position v) :
    wordMass .reflected (position p) word =
      (1 / 2 : ℝ) ^ (word.length - wallDepartures p word) := by
  rw [← prefixWeight_reflected_departure]
  induction word generalizing p with
  | nil =>
    have hp := hword p (start_mem_vertices p [])
    simp [wordMass, terminalMass, prefixWeight, hp]
  | cons b bs ih =>
    have hp := hword p (start_mem_vertices p (b :: bs))
    have htail : ∀ v ∈ vertices (step p b) bs, 0 ≤ position v :=
      fun v hv ↦ hword v (List.mem_cons_of_mem _ hv)
    rw [wordMass, ← position_step, ih htail, prefixWeight, stepMass]
    by_cases hwall : position p = 0
    · simp [hwall, first_step_eq_true_at_wall hwall hword]
    · have hpos : 0 < position p := by omega
      simp [hpos, hwall]

theorem wordMass_of_admissible {kind : WalkKind} {p : Site} {word : List Bool}
    (hword : ∀ v ∈ vertices p word, admissiblePosition kind (position v)) :
    wordMass kind (position p) word =
      prefixWeight (fun v ↦ if forcedDeparture kind (position v) then 1 else 1 / 2) p word := by
  cases kind with
  | full => rw [wordMass_full]; simp [forcedDeparture, prefixWeight_const]
  | killed => rw [wordMass_killed_of_positive hword]; simp [forcedDeparture, prefixWeight_const]
  | reflected =>
    rw [wordMass_reflected_of_nonneg hword]
    exact (prefixWeight_reflected_departure (1 / 2 : ℝ) p word).symm

theorem wordMass_eq_zero_of_visits_inadmissible {kind : WalkKind} {p v : Site} {word : List Bool}
    (hv : v ∈ vertices p word) (hbad : ¬ admissiblePosition kind (position v)) :
    wordMass kind (position p) word = 0 := by
  induction word generalizing p with
  | nil =>
    have : v = p := by simpa [vertices] using hv
    subst v
    cases kind <;> simp_all [admissiblePosition, wordMass, terminalMass]
  | cons b bs ih =>
    rcases List.mem_cons.mp hv with hvp | htail
    · subst v
      cases kind with
      | full => exact False.elim (hbad trivial)
      | killed => simp [wordMass, stepMass, show ¬ 0 < position p from hbad]
      | reflected =>
        have hneg : position p < 0 := lt_of_not_ge hbad
        simp [wordMass, stepMass, not_lt_of_ge hneg.le, hneg.ne]
    · rw [wordMass, ← position_step, ih htail, mul_zero]

/-- Total mass at a fixed length. The killed walk gives a subprobability law. -/
noncomputable def totalWordMass (kind : WalkKind) (i : ℤ) (n : ℕ) : ℝ :=
  ∑ word : Fin n → Bool, wordMass kind i (List.ofFn word)

theorem totalWordMass_zero (kind : WalkKind) (i : ℤ) :
    totalWordMass kind i 0 = terminalMass kind i := by
  let _ : Unique (Fin 0 → Bool) := ⟨⟨fun j ↦ Fin.elim0 j⟩, fun _ ↦ funext fun j ↦ Fin.elim0 j⟩
  rw [totalWordMass, Fintype.sum_unique, List.ofFn_zero, wordMass]

theorem totalWordMass_succ (kind : WalkKind) (i : ℤ) (n : ℕ) :
    totalWordMass kind i (n + 1) =
      stepMass kind i true * totalWordMass kind (i + 1) n +
        stepMass kind i false * totalWordMass kind (i - 1) n := by
  rw [totalWordMass,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ, wordMass, ← Finset.mul_sum, totalWordMass, ← sub_eq_add_neg]

theorem totalWordMass_full (i : ℤ) (n : ℕ) : totalWordMass .full i n = 1 := by
  induction n generalizing i with
  | zero => rw [totalWordMass_zero, terminalMass]
  | succ n ih => rw [totalWordMass_succ, ih, ih]; norm_num [stepMass]

theorem totalWordMass_reflected {i : ℤ} (hi : 0 ≤ i) (n : ℕ) :
    totalWordMass .reflected i n = 1 := by
  induction n generalizing i with
  | zero => simp [totalWordMass_zero, terminalMass, hi]
  | succ n ih =>
    rw [totalWordMass_succ, ih (by omega : 0 ≤ i + 1)]
    by_cases hpos : 0 < i
    · rw [ih (by omega : 0 ≤ i - 1)]
      norm_num [stepMass, hpos]
    · have hzero : i = 0 := by omega
      simp [hzero, stepMass]

theorem totalWordMass_killed_le_one (i : ℤ) (n : ℕ) : totalWordMass .killed i n ≤ 1 := by
  induction n generalizing i with
  | zero => rw [totalWordMass_zero]; simp only [terminalMass]; split_ifs <;> norm_num
  | succ n ih =>
    rw [totalWordMass_succ]
    simp only [stepMass, Bool.false_eq_true, ite_true, ite_false, ← sub_eq_add_neg]
    split_ifs <;> nlinarith [ih (i + 1), ih (i - 1)]

private theorem endpoint_eq_iff_position {p q : Site} (hpq : time p ≤ time q)
    (word : Fin (stepCount p q) → Bool) :
    endpoint p (List.ofFn word) = q ↔ position (endpoint p (List.ofFn word)) = position q := by
  refine ⟨congrArg position, ?_⟩
  intro hspace
  have htime : time (endpoint p (List.ofFn word)) = time q := by
    rw [time_endpoint, List.length_ofFn, time_add_stepCount hpq]
  simp only [time, position] at htime hspace
  apply Prod.ext <;> omega

/-- The expectation in (2.13) with the terminal normalization kept outside. -/
@[expose] noncomputable def walkPrefixExpectation (kind : WalkKind) (V : Site → ℝ) (p q : Site) : ℝ :=
  ∑ word : Fin (stepCount p q) → Bool,
    if position (endpoint p (List.ofFn word)) = position q then
      wordMass kind (position p) (List.ofFn word) * prefixWeight V p (List.ofFn word)
    else 0

theorem walkPrefixExpectation_eq_zero_of_inadmissible_end {kind : WalkKind} {V : Site → ℝ}
    {p q : Site} (hbad : ¬ admissiblePosition kind (position q)) :
    walkPrefixExpectation kind V p q = 0 := by
  unfold walkPrefixExpectation
  apply Finset.sum_eq_zero
  intro word _
  by_cases he : position (endpoint p (List.ofFn word)) = position q
  · have hbad' : ¬ admissiblePosition kind (position (endpoint p (List.ofFn word))) := by
      simpa only [he] using hbad
    have h := wordMass_eq_zero_of_visits_inadmissible (endpoint_mem_vertices p (List.ofFn word)) hbad'
    simp [he, h]
  · simp [he]

theorem walkPrefixExpectation_eq_prefixPartition {kind : WalkKind} (V : Site → ℝ)
    {p q : Site} (hpq : time p ≤ time q) (hq : admissiblePosition kind (position q)) :
    walkPrefixExpectation kind V p q = prefixPartition
      (fun v ↦ (if forcedDeparture kind (position v) then 1 else 1 / 2) *
        if admissiblePosition kind (position v) then V v else 0) p q := by
  classical
  unfold walkPrefixExpectation prefixPartition
  apply Finset.sum_congr rfl
  intro word _
  have hiff := endpoint_eq_iff_position hpq word
  by_cases he : endpoint p (List.ofFn word) = q
  · simp only [ite_eq_left he, ite_eq_left (hiff.mp he)]
    by_cases hgood : ∀ v ∈ vertices p (List.ofFn word), admissiblePosition kind (position v)
    · rw [wordMass_of_admissible hgood, prefixWeight_mul]
      congr 1
      apply prefixWeight_congr
      intro v hv
      exact (ite_eq_left (hgood v hv)).symm
    · push Not at hgood
      obtain ⟨v, hv, hbad⟩ := hgood
      have hne : v ≠ endpoint p (List.ofFn word) := fun h ↦ hbad (by simpa only [h, he] using hq)
      rw [wordMass_eq_zero_of_visits_inadmissible hv hbad, zero_mul,
        prefixWeight_eq_zero_of_mem_of_ne_endpoint hv hne (by simp [hbad])]
  · have hspace : ¬ position (endpoint p (List.ofFn word)) = position q := fun hs ↦ he (hiff.mpr hs)
    simp [he, hspace]

/-- Equations (2.13)–(2.14) in the finite word laws. On admissible sites `V` is the rescaled
site weight. Its extension to killed sites is arbitrary, allowing `V^D(v,0)=1`. -/
theorem normalized_partition_eq_walkPrefixExpectation (kind : WalkKind) (w V : Site → ℝ)
    (p q : EvenSite) (N : ℝ) (hN : 0 ≤ N) (hpq : time p ≤ time q)
    (hzero : ∀ v, ¬ admissiblePosition kind (position v) → w v = 0)
    (hV : ∀ v, admissiblePosition kind (position v) → V v =
      (if forcedDeparture kind (position v) then Real.sqrt N else 2 * Real.sqrt N) * w v) :
    N ^ (stepCount p q / 2 + 1) * partition w p q =
      (if forcedDeparture kind (position q) then Real.sqrt N else Real.sqrt N / 2) *
        walkPrefixExpectation kind V p q * V q := by
  by_cases hq : admissiblePosition kind (position q)
  · have hsite (v : Site) : (if admissiblePosition kind (position v) then V v else 0) =
        (if forcedDeparture kind (position v) then Real.sqrt N else 2 * Real.sqrt N) * w v := by
      by_cases hv : admissiblePosition kind (position v)
      · simpa only [ite_eq_left hv] using hV v hv
      · simp [hv, hzero v hv]
    rw [walkPrefixExpectation_eq_prefixPartition V hpq hq, hV q hq]
    simp_rw [hsite]
    exact rescaled_partition_eq_normalized_walkPrefix_mul_end w p q N hN hpq
      (fun v ↦ forcedDeparture kind (position v))
  · rw [partition_eq_zero_of_end_weight (hzero q hq), walkPrefixExpectation_eq_zero_of_inadmissible_end hq]
    simp

/-- The reflected transition with mean wall weight `m` has the local-time factor `m^k`.
Here `k` counts visits strictly before the terminal time. -/
theorem walkPrefixExpectation_reflected_wall_factor (m : ℝ) (p q : Site) :
    walkPrefixExpectation .reflected (fun v ↦ if position v = 0 then m else 1) p q =
      ∑ word : Fin (stepCount p q) → Bool,
        if position (endpoint p (List.ofFn word)) = position q then
          wordMass .reflected (position p) (List.ofFn word) * m ^ wallDepartures p (List.ofFn word)
        else 0 := by
  simp only [walkPrefixExpectation, prefixWeight_wall_factor]

end HalfSpaceKPZ.Polymer
