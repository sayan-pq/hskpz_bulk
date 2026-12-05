module

public import HalfSpaceKPZ.Polymer.WalkLaw
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-! # Reflection of a finite walk at its first visit to zero -/

public section

namespace HalfSpaceKPZ.Polymer

/-- The endpoint of a spatial step word starting at `i`. -/
@[expose] def walkEnd (i : ℤ) : List Bool → ℤ
  | [] => i
  | b :: bs => walkEnd (i + if b then 1 else -1) bs

theorem walkEnd_eq_position_endpoint (p : Site) (word : List Bool) :
    walkEnd (position p) word = position (endpoint p word) := by
  induction word generalizing p with
  | nil => simp [walkEnd, endpoint]
  | cons b bs ih =>
    rw [walkEnd, ← position_step, ih]
    simp only [endpoint, List.foldl_cons]

/-- Departure membership can be read at the unique time index determined by the marked site. -/
theorem mem_departures_iff_walkEnd_take {p v : Site} {word : List Bool} :
    v ∈ (vertices p word).dropLast ↔
      time p ≤ time v ∧ (time v - time p).toNat < word.length ∧
        walkEnd (position p) (word.take (time v - time p).toNat) = position v := by
  rw [mem_departures_iff_take]
  constructor
  · rintro ⟨d, hd, hv⟩
    have ht := time_endpoint p (word.take d)
    rw [hv, List.length_take, min_eq_left hd.le] at ht
    have hd' : (time v - time p).toNat = d := by omega
    exact ⟨by omega, hd' ▸ hd, by rw [hd', walkEnd_eq_position_endpoint, hv]⟩
  · rintro ⟨hpv, hd, hpos⟩
    have ht := time_endpoint p (word.take (time v - time p).toNat)
    rw [List.length_take, min_eq_left hd.le] at ht
    have htime : time (endpoint p (word.take (time v - time p).toNat)) = time v := by omega
    rw [walkEnd_eq_position_endpoint] at hpos
    refine ⟨_, hd, ?_⟩
    rw [← time_position_coordinates (endpoint p (word.take (time v - time p).toNat)),
      htime, hpos, time_position_coordinates]

theorem walkEnd_add (i j : ℤ) (word : List Bool) :
    walkEnd (i + j) word = i + walkEnd j word := by
  induction word generalizing j with
  | nil => rfl
  | cons b bs ih => rw [walkEnd, walkEnd, add_assoc, ih]

theorem walkEnd_append (i : ℤ) (u v : List Bool) : walkEnd i (u ++ v) = walkEnd (walkEnd i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append, walkEnd, walkEnd, ih]

private theorem terminalMass_mul_wordMass (kind : WalkKind) (i : ℤ) (word : List Bool) :
    terminalMass kind i * wordMass kind i word = wordMass kind i word := by
  cases kind with
  | full => simp [terminalMass]
  | killed =>
    by_cases hi : 0 < i
    · simp [terminalMass, hi]
    · cases word <;> simp [terminalMass, wordMass, stepMass, hi]
  | reflected =>
    by_cases hi : 0 ≤ i
    · simp [terminalMass, hi]
    · have hneg : i < 0 := lt_of_not_ge hi
      cases word <;> simp [terminalMass, wordMass, stepMass, hi, not_lt_of_ge hneg.le, hneg.ne]

theorem wordMass_append (kind : WalkKind) (i : ℤ) (u v : List Bool) :
    wordMass kind i (u ++ v) = wordMass kind i u * wordMass kind (walkEnd i u) v := by
  induction u generalizing i with
  | nil => simpa only [List.nil_append, walkEnd, wordMass] using (terminalMass_mul_wordMass kind i v).symm
  | cons b bs ih =>
    rw [List.cons_append, wordMass, ih, wordMass, walkEnd, mul_assoc]

/-- When a weighted word is cut at a mark, the cut-site weight is in the outgoing piece. -/
theorem weightedWordMass_append (kind : WalkKind) (V : Site → ℝ) (p : Site) (u v : List Bool) :
    wordMass kind (position p) (u ++ v) * prefixWeight V p (u ++ v) =
      (wordMass kind (position p) u * prefixWeight V p u) *
        (wordMass kind (position (endpoint p u)) v * prefixWeight V (endpoint p u) v) := by
  rw [wordMass_append, prefixWeight_append, walkEnd_eq_position_endpoint]
  ring

/-- Reverse the signs of the increments strictly before the walk first reaches zero. -/
def reflectUntilZero (i : ℤ) : List Bool → List Bool
  | [] => []
  | b :: bs => if i = 0 then b :: bs else (!b) :: reflectUntilZero (i + if b then 1 else -1) bs

@[simp] theorem length_reflectUntilZero (i : ℤ) (word : List Bool) :
    (reflectUntilZero i word).length = word.length := by
  induction word generalizing i with
  | nil => rfl
  | cons b bs ih => simp only [reflectUntilZero]; split <;> simp [ih]

private theorem neg_add_flipped_step (i : ℤ) (b : Bool) :
    -i + (if !b then 1 else -1) = -(i + if b then 1 else -1) := by
  cases b <;> simp <;> omega

theorem reflectUntilZero_involutive (i : ℤ) (word : List Bool) :
    reflectUntilZero (-i) (reflectUntilZero i word) = word := by
  induction word generalizing i with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : i = 0
    · simp [reflectUntilZero, h]
    · simp only [reflectUntilZero, ite_eq_right h, neg_ne_zero.mpr h, Bool.not_not,
        neg_add_flipped_step, ih, ite_false]

theorem reflectUntilZero_hits_zero (i : ℤ) (word : List Bool) :
    0 ∈ walkPositions (-i) (reflectUntilZero i word) ↔ 0 ∈ walkPositions i word := by
  induction word generalizing i with
  | nil => simp [walkPositions, reflectUntilZero, eq_comm]
  | cons b bs ih =>
    by_cases h : i = 0
    · simp [h, reflectUntilZero]
    · simp only [reflectUntilZero, ite_eq_right h, walkPositions, List.mem_cons,
        neg_add_flipped_step, ih]
      simp [h, Ne.symm h]

theorem walkEnd_reflectUntilZero_of_hits_zero {i : ℤ} {word : List Bool}
    (h : 0 ∈ walkPositions i word) : walkEnd (-i) (reflectUntilZero i word) = walkEnd i word := by
  induction word generalizing i with
  | nil =>
    have hi : i = 0 := by simpa [walkPositions, eq_comm] using h
    simp [hi, walkEnd, reflectUntilZero]
  | cons b bs ih =>
    by_cases hi : i = 0
    · simp [reflectUntilZero, hi]
    · have ht : 0 ∈ walkPositions (i + if b then 1 else -1) bs := by
        simpa [walkPositions, Ne.symm hi] using h
      simp only [reflectUntilZero, ite_eq_right hi, walkEnd, neg_add_flipped_step]
      exact ih ht

theorem walkHitsZero_of_nonpos_start_of_nonneg_end {i : ℤ} {word : List Bool}
    (hi : i ≤ 0) (hj : 0 ≤ walkEnd i word) : 0 ∈ walkPositions i word := by
  induction word generalizing i with
  | nil =>
    have hzero : i = 0 := le_antisymm hi hj
    simp [walkPositions, hzero]
  | cons b bs ih =>
    by_cases hzero : i = 0
    · simp [walkPositions, hzero]
    · apply List.mem_cons_of_mem
      apply ih _ hj
      cases b <;> simp <;> omega

theorem walkPositions_pos_of_no_zero {i : ℤ} {word : List Bool} (hi : 0 < i)
    (h : 0 ∉ walkPositions i word) : ∀ x ∈ walkPositions i word, 0 < x := by
  induction word generalizing i with
  | nil => simpa [walkPositions] using hi
  | cons b bs ih =>
    have ht : 0 ∉ walkPositions (i + if b then 1 else -1) bs :=
      fun htail ↦ h (List.mem_cons_of_mem _ htail)
    have hnext : i + (if b then 1 else -1) ≠ 0 := by
      intro hz
      apply ht
      cases bs <;> simp [walkPositions, hz]
    have hpos : 0 < i + (if b then 1 else -1) := by cases b <;> simp at hnext ⊢ <;> omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hi
    · exact ih hpos ht x hx'

private def reflectWord (i : ℤ) {n : ℕ} (word : Fin n → Bool) : Fin n → Bool :=
  fun j ↦ (reflectUntilZero i (List.ofFn word))[j.val]'(by simp)

private theorem ofFn_reflectWord (i : ℤ) {n : ℕ} (word : Fin n → Bool) :
    List.ofFn (reflectWord i word) = reflectUntilZero i (List.ofFn word) := by
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    simp [List.getElem_ofFn, reflectWord]

private def reflectWordEquiv (i : ℤ) (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := reflectWord i
  invFun := reflectWord (-i)
  left_inv word := by
    apply List.ofFn_injective
    rw [ofFn_reflectWord, ofFn_reflectWord, reflectUntilZero_involutive]
  right_inv word := by
    apply List.ofFn_injective
    rw [ofFn_reflectWord, ofFn_reflectWord]
    simpa only [neg_neg] using reflectUntilZero_involutive (-i) (List.ofFn word)

theorem wordMass_killed_eq_if_hits_zero {i : ℤ} (hi : 0 < i) (word : List Bool) :
    wordMass .killed i word = if 0 ∈ walkPositions i word then 0 else (1 / 2 : ℝ) ^ word.length := by
  let p : Site := (i, 0)
  have hp : position p = i := by simp [p, position]
  have hvertices : (vertices p word).map position = walkPositions i word := by
    rw [vertices_map_position, hp]
  split_ifs with hzero
  · rw [← hvertices] at hzero
    obtain ⟨v, hv, hz⟩ := List.mem_map.mp hzero
    have hbad : ¬ admissiblePosition .killed (position v) := by simp [hz]
    simpa only [hp] using wordMass_eq_zero_of_visits_inadmissible hv hbad
  · have hpos := walkPositions_pos_of_no_zero hi hzero
    rw [← hvertices] at hpos
    have hword (v : Site) (hv : v ∈ vertices p word) : 0 < position v :=
      hpos _ (List.mem_map_of_mem hv)
    simpa only [hp] using wordMass_killed_of_positive hword

/-- Transition mass at time `n` for the finite walk laws. -/
@[expose] noncomputable def walkTransitionMass (kind : WalkKind) (n : ℕ) (i j : ℤ) : ℝ :=
  ∑ word : Fin n → Bool, if walkEnd i (List.ofFn word) = j then wordMass kind i (List.ofFn word) else 0

theorem walkTransitionMass_zero (kind : WalkKind) (i j : ℤ) :
    walkTransitionMass kind 0 i j = if i = j then terminalMass kind i else 0 := by
  let _ : Unique (Fin 0 → Bool) := ⟨⟨fun k ↦ Fin.elim0 k⟩, fun _ ↦ funext fun k ↦ Fin.elim0 k⟩
  rw [walkTransitionMass, Fintype.sum_unique, List.ofFn_zero, walkEnd, wordMass]

/-- A zero-time first leg forces the first noise mark to be at the starting site. -/
theorem walkTransitionMass_zero_of_admissible (kind : WalkKind) {i : ℤ}
    (hi : admissiblePosition kind i) (j : ℤ) :
    walkTransitionMass kind 0 i j = if i = j then 1 else 0 := by
  rw [walkTransitionMass_zero]
  cases kind <;> simp_all [terminalMass, admissiblePosition]

theorem walkTransitionMass_succ (kind : WalkKind) (n : ℕ) (i j : ℤ) :
    walkTransitionMass kind (n + 1) i j =
      stepMass kind i true * walkTransitionMass kind n (i + 1) j +
        stepMass kind i false * walkTransitionMass kind n (i - 1) j := by
  rw [walkTransitionMass,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ, walkEnd, wordMass, walkTransitionMass, Finset.mul_sum,
    mul_ite, ← sub_eq_add_neg]

/-- `q_d` in the manuscript is the full-space transition from zero. -/
@[expose] noncomputable def simpleWalkMass (n : ℕ) (j : ℤ) : ℝ := walkTransitionMass .full n 0 j

theorem walkTransitionMass_full (n : ℕ) (i j : ℤ) :
    walkTransitionMass .full n i j = simpleWalkMass n (j - i) := by
  unfold simpleWalkMass walkTransitionMass
  simp only [wordMass_full, List.length_ofFn]
  apply Finset.sum_congr rfl
  intro word _
  have h := walkEnd_add i 0 (List.ofFn word)
  rw [add_zero] at h
  have hiff : walkEnd i (List.ofFn word) = j ↔ walkEnd 0 (List.ofFn word) = j - i := by
    rw [h]
    omega
  simp [hiff]

private theorem reflected_word_sum {i j : ℤ} (hi : 0 < i) (hj : 0 < j) (n : ℕ) :
    (∑ word : Fin n → Bool, if walkEnd i (List.ofFn word) = j ∧ 0 ∈ walkPositions i (List.ofFn word)
      then (1 / 2 : ℝ) ^ n else 0) = walkTransitionMass .full n (-i) j := by
  unfold walkTransitionMass
  simp only [wordMass_full, List.length_ofFn]
  apply Fintype.sum_equiv (reflectWordEquiv i n)
  intro word
  change (if walkEnd i (List.ofFn word) = j ∧ 0 ∈ walkPositions i (List.ofFn word)
      then (1 / 2 : ℝ) ^ n else 0) =
    (if walkEnd (-i) (List.ofFn (reflectWord i word)) = j then (1 / 2 : ℝ) ^ n else 0)
  rw [ofFn_reflectWord]
  have hiff : (walkEnd i (List.ofFn word) = j ∧ 0 ∈ walkPositions i (List.ofFn word)) ↔
      walkEnd (-i) (reflectUntilZero i (List.ofFn word)) = j := by
    constructor
    · rintro ⟨he, hh⟩
      rw [walkEnd_reflectUntilZero_of_hits_zero hh, he]
    · intro he
      have hh : 0 ∈ walkPositions i (List.ofFn word) :=
        (reflectUntilZero_hits_zero i _).mp
          (walkHitsZero_of_nonpos_start_of_nonneg_end (by omega) (he ▸ hj.le))
      exact ⟨(walkEnd_reflectUntilZero_of_hits_zero hh).symm.trans he, hh⟩
  simp [hiff]

/-- The killed transition is the unrestricted transition minus the reflected contribution. -/
theorem walkTransitionMass_killed {i j : ℤ} (hi : 0 < i) (hj : 0 < j) (n : ℕ) :
    walkTransitionMass .killed n i j = simpleWalkMass n (j - i) - simpleWalkMass n (j + i) := by
  rw [← walkTransitionMass_full n i j, ← sub_neg_eq_add, ← walkTransitionMass_full n (-i) j,
    ← reflected_word_sum hi hj n]
  unfold walkTransitionMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro word _
  rw [wordMass_killed_eq_if_hits_zero hi, wordMass_full, List.length_ofFn]
  by_cases he : walkEnd i (List.ofFn word) = j <;>
    by_cases hh : 0 ∈ walkPositions i (List.ofFn word) <;> simp [he, hh]

theorem walkTransitionMass_full_neg_neg (n : ℕ) (i j : ℤ) :
    walkTransitionMass .full n (-i) (-j) = walkTransitionMass .full n i j := by
  induction n generalizing i with
  | zero => simp [walkTransitionMass_zero, terminalMass]
  | succ n ih =>
    rw [walkTransitionMass_succ, walkTransitionMass_succ]
    have h₁ : -i + 1 = -(i - 1) := by omega
    have h₂ : -i - 1 = -(i + 1) := by omega
    rw [h₁, h₂, ih, ih]
    simp [stepMass, add_comm]

theorem simpleWalkMass_neg (n : ℕ) (j : ℤ) : simpleWalkMass n (-j) = simpleWalkMass n j := by
  simpa only [simpleWalkMass, neg_zero] using walkTransitionMass_full_neg_neg n 0 j

theorem walkTransitionMass_killed_eq_zero_of_start_nonpos {i : ℤ} (hi : i ≤ 0) (n : ℕ) (j : ℤ) :
    walkTransitionMass .killed n i j = 0 := by
  unfold walkTransitionMass
  apply Finset.sum_eq_zero
  intro word _
  have h (steps : List Bool) : wordMass .killed i steps = 0 := by
    cases steps <;> simp [wordMass, terminalMass, stepMass, not_lt.mpr hi]
  simp [h]

theorem walkTransitionMass_killed_eq_zero_of_end_nonpos (i : ℤ) {j : ℤ} (hj : j ≤ 0) (n : ℕ) :
    walkTransitionMass .killed n i j = 0 := by
  unfold walkTransitionMass
  apply Finset.sum_eq_zero
  intro word _
  split
  · rename_i hend
    let p : Site := (i, 0)
    have hp : position p = i := by simp [p, position]
    have hpj : position (endpoint p (List.ofFn word)) = j := by
      rw [← walkEnd_eq_position_endpoint, hp, hend]
    have h := wordMass_eq_zero_of_visits_inadmissible (kind := .killed)
      (endpoint_mem_vertices p (List.ofFn word)) (by simpa [hpj] using not_lt.mpr hj)
    simpa only [hp] using h
  · rfl

/-- The killed difference formula extends to either endpoint on the wall. -/
theorem walkTransitionMass_killed_nonneg {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (n : ℕ) :
    walkTransitionMass .killed n i j = simpleWalkMass n (j - i) - simpleWalkMass n (j + i) := by
  rcases hi.eq_or_lt with hi0 | hi'
  · subst i
    rw [walkTransitionMass_killed_eq_zero_of_start_nonpos le_rfl]
    simp
  · rcases hj.eq_or_lt with hj0 | hj'
    · subst j
      rw [walkTransitionMass_killed_eq_zero_of_end_nonpos _ le_rfl]
      simp [simpleWalkMass_neg]
    · exact walkTransitionMass_killed hi' hj' n

/-- Folding the full walk at zero adds the positive and negative target masses, with one
contribution at zero. -/
noncomputable def foldedFullTransition (n : ℕ) (i j : ℤ) : ℝ :=
  walkTransitionMass .full n i j + if j = 0 then 0 else walkTransitionMass .full n i (-j)

private theorem foldedFullTransition_succ (n : ℕ) (i j : ℤ) :
    foldedFullTransition (n + 1) i j =
      (foldedFullTransition n (i + 1) j + foldedFullTransition n (i - 1) j) / 2 := by
  unfold foldedFullTransition
  simp only [walkTransitionMass_succ, stepMass]
  split_ifs <;> ring

theorem foldedFullTransition_neg (n : ℕ) (i j : ℤ) :
    foldedFullTransition n (-i) j = foldedFullTransition n i j := by
  unfold foldedFullTransition
  by_cases hj : j = 0
  · subst j
    simp only [ite_true, add_zero]
    simpa only [neg_zero] using walkTransitionMass_full_neg_neg n i 0
  · simp only [ite_eq_right hj, walkTransitionMass_full_neg_neg]
    have h := walkTransitionMass_full_neg_neg n i (-j)
    rw [neg_neg] at h
    rw [h, add_comm]

theorem walkTransitionMass_reflected_eq_foldedFull {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (n : ℕ) :
    walkTransitionMass .reflected n i j = foldedFullTransition n i j := by
  induction n generalizing i with
  | zero =>
    have h : j ≠ 0 → i ≠ -j := by omega
    by_cases hz : j = 0
    · simp [foldedFullTransition, walkTransitionMass_zero, terminalMass, hi, hz]
    · simp [foldedFullTransition, walkTransitionMass_zero, terminalMass, hi, hz, h hz]
  | succ n ih =>
    rw [walkTransitionMass_succ, foldedFullTransition_succ]
    by_cases hpos : 0 < i
    · rw [ih (by omega : 0 ≤ i + 1), ih (by omega : 0 ≤ i - 1)]
      simp [stepMass, hpos]
      ring
    · have hzero : i = 0 := by omega
      subst i
      simp only [stepMass, lt_irrefl, ite_false, and_self, ite_true, one_mul,
        Bool.false_eq_true, and_false, zero_mul, add_zero, zero_add, zero_sub]
      rw [ih zero_le_one, foldedFullTransition_neg]
      ring

theorem walkTransitionMass_reflected {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (n : ℕ) :
    walkTransitionMass .reflected n i j = simpleWalkMass n (j - i) +
      if j = 0 then 0 else simpleWalkMass n (-j - i) := by
  rw [walkTransitionMass_reflected_eq_foldedFull hi hj, foldedFullTransition,
    walkTransitionMass_full, walkTransitionMass_full]

/-- The wall multiplier combines the two images even when the endpoint lands at zero. -/
theorem normalized_walkTransitionMass_reflected {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (n : ℕ) (r : ℝ) :
    (if j = 0 then r else r / 2) * walkTransitionMass .reflected n i j =
      (r / 2) * (simpleWalkMass n (j - i) + simpleWalkMass n (j + i)) := by
  rw [walkTransitionMass_reflected hi hj]
  have h : -j - i = -(j + i) := by omega
  rw [h, simpleWalkMass_neg]
  by_cases hz : j = 0
  · subst j
    simp [simpleWalkMass_neg]
    ring
  · simp [hz]

/-- The tilted reflected transition in the manuscript's definition of `π`. Local time counts
visits to zero before step `n`, so it excludes the terminal point even when it is zero. -/
@[expose] noncomputable def reflectedTiltedTransition (m : ℝ) (n : ℕ) (i j : ℤ) : ℝ :=
  ∑ word : Fin n → Bool, if walkEnd i (List.ofFn word) = j then
    wordMass .reflected i (List.ofFn word) * m ^ (walkPositions i (List.ofFn word)).dropLast.count 0
  else 0

theorem reflectedTiltedTransition_nonneg {m : ℝ} (hm : 0 ≤ m) (n : ℕ) (i j : ℤ) :
    0 ≤ reflectedTiltedTransition m n i j := by
  unfold reflectedTiltedTransition
  refine Finset.sum_nonneg fun w _ ↦ ?_
  split_ifs
  · exact mul_nonneg (wordMass_nonneg ..) (pow_nonneg hm _)
  · rfl

@[simp] theorem reflectedTiltedTransition_zero (m : ℝ) (i j : ℤ) :
    reflectedTiltedTransition m 0 i j = if i = j ∧ 0 ≤ i then 1 else 0 := by
  let _ : Unique (Fin 0 → Bool) := ⟨⟨fun k ↦ Fin.elim0 k⟩, fun _ ↦ funext fun k ↦ Fin.elim0 k⟩
  rw [reflectedTiltedTransition, Fintype.sum_unique, List.ofFn_zero]
  by_cases he : i = j <;> simp [he, walkEnd, walkPositions, wordMass, terminalMass]

/-- No boundary tilt is incurred on the zero-time first leg of a Robin chain. -/
theorem reflectedTiltedTransition_zero_of_nonneg (m : ℝ) {i : ℤ} (hi : 0 ≤ i) (j : ℤ) :
    reflectedTiltedTransition m 0 i j = if i = j then 1 else 0 := by
  simp [hi]

private theorem count_dropLast_walkPositions_cons (i : ℤ) (b : Bool) (word : List Bool) :
    (walkPositions i (b :: word)).dropLast.count 0 = (if i = 0 then 1 else 0) +
      (walkPositions (i + if b then 1 else -1) word).dropLast.count 0 := by
  have hne : walkPositions (i + if b then 1 else -1) word ≠ [] := by
    cases word <;> simp [walkPositions]
  rw [walkPositions, List.dropLast_cons_of_ne_nil hne, List.count_cons]
  by_cases hi : i = 0 <;> simp [hi, Nat.add_comm]

private theorem count_dropLast_walkPositions_append (i : ℤ) (u v : List Bool) :
    (walkPositions i (u ++ v)).dropLast.count 0 = (walkPositions i u).dropLast.count 0 +
      (walkPositions (walkEnd i u) v).dropLast.count 0 := by
  induction u generalizing i with
  | nil => simp [walkPositions, walkEnd]
  | cons b bs ih =>
    rw [List.cons_append, count_dropLast_walkPositions_cons, ih,
      count_dropLast_walkPositions_cons, walkEnd, Nat.add_assoc]

private noncomputable abbrev tiltedWordMass (a : ℝ) (i : ℤ) (u : List Bool) : ℝ :=
  wordMass .reflected i u * a ^ (walkPositions i u).dropLast.count 0

private theorem tiltedWordMass_append (a : ℝ) (i : ℤ) (u v : List Bool) :
    tiltedWordMass a i (u ++ v) = tiltedWordMass a i u * tiltedWordMass a (walkEnd i u) v := by
  simp only [tiltedWordMass, wordMass_append, count_dropLast_walkPositions_append, pow_add]
  ring

/-- Consecutive marks specify a step count from the previous mark and a spatial coordinate. -/
@[expose] def walkThrough (i : ℤ) (word : List Bool) : List (ℕ × ℤ) → Prop
  | [] => True
  | (d, j) :: marks => walkEnd i (word.take d) = j ∧ walkThrough j (word.drop d) marks

instance (i : ℤ) (word : List Bool) (marks : List (ℕ × ℤ)) : Decidable (walkThrough i word marks) := by
  induction marks generalizing i word with
  | nil => exact isTrue trivial
  | cons k marks ih =>
    rcases k with ⟨d, j⟩
    let _ := ih j (word.drop d)
    exact inferInstanceAs (Decidable (walkEnd i (word.take d) = j ∧ walkThrough j (word.drop d) marks))

/-- Convert absolute sites into the durations and spatial coordinates used by `walkThrough`. -/
@[expose] def relativeMarks (start : ℤ) : List Site → List (ℕ × ℤ)
  | [] => []
  | v :: marks => ((time v - start).toNat, position v) :: relativeMarks (time v) marks

/-- Increasing sites lie on a word precisely when the corresponding prescribed
positions occur after the prescribed gaps. The marks all precede the terminal time. -/
theorem walkThrough_relativeMarks_iff {p : Site} {word : List Bool} {marks : List Site}
    (horder : marks.Pairwise (fun u v ↦ time u < time v))
    (hwindow : ∀ v ∈ marks, time p ≤ time v ∧ time v < time (endpoint p word)) :
    walkThrough (position p) word (relativeMarks (time p) marks) ↔
      ∀ v ∈ marks, v ∈ (vertices p word).dropLast := by
  induction marks generalizing p word with
  | nil => simp [relativeMarks, walkThrough]
  | cons v marks ih =>
    have hwv := hwindow v (List.mem_cons_self ..)
    let d := (time v - time p).toNat
    have hlt : d < word.length := by
      have h := hwv.2
      rw [time_endpoint] at h
      dsimp [d]
      omega
    have hcutTime : time (endpoint p (word.take d)) = time v := by
      rw [time_endpoint, List.length_take, min_eq_left hlt.le]
      dsimp [d]
      have := hwv.1
      omega
    have hhead : walkEnd (position p) (word.take d) = position v ↔
        v ∈ (vertices p word).dropLast := by
      rw [mem_departures_iff_walkEnd_take]
      simp only [hwv.1, true_and, ← show d = (time v - time p).toNat from rfl, hlt]
    have htail (h : walkEnd (position p) (word.take d) = position v) :
        walkThrough (position v) (word.drop d) (relativeMarks (time v) marks) ↔
          ∀ u ∈ marks, u ∈ (vertices p word).dropLast := by
      have hv : endpoint p (word.take d) = v := by
        rw [walkEnd_eq_position_endpoint] at h
        rw [← time_position_coordinates (endpoint p (word.take d)), hcutTime, h, time_position_coordinates]
      have hend : endpoint v (word.drop d) = endpoint p word := by
        rw [← hv]
        simp only [endpoint, ← List.foldl_append, List.take_append_drop]
      have hwin : ∀ u ∈ marks, time v ≤ time u ∧ time u < time (endpoint v (word.drop d)) := by
        intro u hu
        refine ⟨(List.pairwise_cons.mp horder).1 u hu |>.le, ?_⟩
        rw [hend]
        exact (hwindow u (List.mem_cons_of_mem _ hu)).2
      rw [ih horder.tail hwin]
      have hsplit : (vertices p word).dropLast =
          (vertices p (word.take d)).dropLast ++ (vertices v (word.drop d)).dropLast := by
        rw [← hv, ← departures_append, List.take_append_drop]
      constructor
      · intro h u hu
        rw [hsplit, List.mem_append]
        exact Or.inr (h u hu)
      · intro h u hu
        have hm := h u hu
        rw [hsplit, List.mem_append] at hm
        refine hm.resolve_left fun hfirst ↦ ?_
        have ht := time_lt_of_mem_departures hfirst
        rw [hcutTime] at ht
        exact (not_lt_of_ge (hwin u hu).1) ht
    change (walkEnd (position p) (word.take d) = position v ∧ _) ↔ _
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨hv, hm⟩
      exact ⟨hhead.mp hv, (htail hv).mp hm⟩
    · rintro ⟨hv, hm⟩
      exact ⟨hhead.mpr hv, (htail (hhead.mpr hv)).mpr hm⟩

@[reducible] private def markedDuration (n : ℕ) : List (ℕ × ℤ) → ℕ
  | [] => n
  | (d, _) :: marks => d + markedDuration n marks

private theorem markedDuration_relativeMarks {start finish : ℤ} {marks : List Site}
    (hsf : start ≤ finish) (horder : marks.Pairwise (fun u v ↦ time u < time v))
    (hwindow : ∀ v ∈ marks, start ≤ time v ∧ time v ≤ finish) :
    markedDuration (finish - marks.foldl (fun _ v ↦ time v) start).toNat
      (relativeMarks start marks) = (finish - start).toNat := by
  induction marks generalizing start with
  | nil => rfl
  | cons v marks ih =>
    have hv := hwindow v (List.mem_cons_self ..)
    have htail : ∀ u ∈ marks, time v ≤ time u ∧ time u ≤ finish := fun u hu ↦
      ⟨((List.pairwise_cons.mp horder).1 u hu).le, (hwindow u (List.mem_cons_of_mem _ hu)).2⟩
    simp only [relativeMarks, List.foldl_cons, markedDuration]
    rw [ih hv.2 horder.tail htail]
    omega

private noncomputable def markedWordTransition (mass : ℤ → List Bool → ℝ) (n : ℕ) (i j : ℤ)
    (marks : List (ℕ × ℤ)) : ℝ :=
  ∑ word : Fin (markedDuration n marks) → Bool,
    if walkThrough i (List.ofFn word) marks ∧ walkEnd i (List.ofFn word) = j then
      mass i (List.ofFn word) else 0

private theorem markedWordTransition_nil (mass : ℤ → List Bool → ℝ) (n : ℕ) (i j : ℤ) :
    markedWordTransition mass n i j [] =
      ∑ word : Fin n → Bool, if walkEnd i (List.ofFn word) = j then mass i (List.ofFn word) else 0 := by
  unfold markedWordTransition
  apply Finset.sum_congr rfl
  intro word _
  change Fin n → Bool at word
  by_cases h : walkEnd i (List.ofFn word) = j <;> simp [walkThrough, h]

/-- The constrained reflected transition crosses all marks at their prescribed times.
The final gap length is `n`. -/
noncomputable def reflectedMarkedTransition (a : ℝ) (n : ℕ) (i j : ℤ)
    (marks : List (ℕ × ℤ)) : ℝ :=
  markedWordTransition (tiltedWordMass a) n i j marks

@[simp] theorem reflectedMarkedTransition_nil (a : ℝ) (n : ℕ) (i j : ℤ) :
    reflectedMarkedTransition a n i j [] = reflectedTiltedTransition a n i j := by
  rw [reflectedMarkedTransition, markedWordTransition_nil, reflectedTiltedTransition]

/-- The full-space or killed walk constrained to visit its prescribed marks. -/
noncomputable def walkMarkedTransition (kind : WalkKind) (n : ℕ) (i j : ℤ)
    (marks : List (ℕ × ℤ)) : ℝ :=
  markedWordTransition (wordMass kind) n i j marks

@[simp] theorem walkMarkedTransition_nil (kind : WalkKind) (n : ℕ) (i j : ℤ) :
    walkMarkedTransition kind n i j [] = walkTransitionMass kind n i j := by
  rw [walkMarkedTransition, markedWordTransition_nil, walkTransitionMass]

private theorem ofFn_append_words {d n : ℕ} (u : Fin d → Bool) (v : Fin n → Bool) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  rw [List.ofFn_add]
  simp [show ∀ k : Fin d, k.castLE (Nat.le_add_right d n) = k.castAdd n from fun _ ↦ rfl]

private theorem markedWordTransition_cons (mass : ℤ → List Bool → ℝ)
    (happend : ∀ i u v, mass i (u ++ v) = mass i u * mass (walkEnd i u) v) (n d : ℕ) (i k j : ℤ)
    (marks : List (ℕ × ℤ)) :
    markedWordTransition mass n i j ((d, k) :: marks) =
      markedWordTransition mass d i k [] * markedWordTransition mass n k j marks := by
  classical
  rw [markedWordTransition_nil]
  unfold markedWordTransition
  change (∑ word : Fin (d + markedDuration n marks) → Bool, _) = _
  rw [← (Fin.appendEquiv (α := Bool) d (markedDuration n marks)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hword : List.ofFn ((Fin.appendEquiv d (markedDuration n marks)) (u, v)) =
      List.ofFn u ++ List.ofFn v := ofFn_append_words u v
  rw [hword]
  have htake : (List.ofFn u ++ List.ofFn v).take d = List.ofFn u := by
    simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn u) (l₂ := List.ofFn v))
  have hdrop : (List.ofFn u ++ List.ofFn v).drop d = List.ofFn v := by
    simpa only [List.length_ofFn] using (List.drop_left (l₁ := List.ofFn u) (l₂ := List.ofFn v))
  simp only [walkThrough, htake, hdrop, walkEnd_append, happend]
  by_cases hu : walkEnd i (List.ofFn u) = k
  · by_cases hv : walkThrough k (List.ofFn v) marks ∧ walkEnd k (List.ofFn v) = j
    · simp [hu, hv.1, hv.2]
    · simp [hu, hv]
  · simp [hu]

theorem reflectedMarkedTransition_cons (a : ℝ) (n d : ℕ) (i k j : ℤ)
    (marks : List (ℕ × ℤ)) :
    reflectedMarkedTransition a n i j ((d, k) :: marks) =
      reflectedTiltedTransition a d i k * reflectedMarkedTransition a n k j marks := by
  rw [← reflectedMarkedTransition_nil a d i k, reflectedMarkedTransition, markedWordTransition_cons]
  · rfl
  · exact tiltedWordMass_append a

theorem walkMarkedTransition_cons (kind : WalkKind) (n d : ℕ) (i k j : ℤ)
    (marks : List (ℕ × ℤ)) :
    walkMarkedTransition kind n i j ((d, k) :: marks) =
      walkTransitionMass kind d i k * walkMarkedTransition kind n k j marks := by
  rw [← walkMarkedTransition_nil kind d i k, walkMarkedTransition, markedWordTransition_cons]
  · rfl
  · exact wordMass_append kind

/-- For two paths constrained to the same marks, the deterministic mass factors into the
product of squared one-leg masses. The zero-time first gap is allowed. -/
theorem reflectedMarkedTransition_sq_cons (a : ℝ) (n d : ℕ) (i k j : ℤ)
    (marks : List (ℕ × ℤ)) :
    reflectedMarkedTransition a n i j ((d, k) :: marks) ^ 2 =
      reflectedTiltedTransition a d i k ^ 2 * reflectedMarkedTransition a n k j marks ^ 2 := by
  rw [reflectedMarkedTransition_cons, mul_pow]

private theorem markedWordTransition_eq_sum_departureMarks (mass : ℤ → List Bool → ℝ) {p q : Site}
    (hpq : time p ≤ time q) {marks : List Site}
    (horder : marks.Pairwise (fun u v ↦ time u < time v))
    (hwindow : ∀ v ∈ marks, time p ≤ time v ∧ time v < time q) :
    markedWordTransition mass (time q - marks.foldl (fun _ v ↦ time v) (time p)).toNat
        (position p) (position q) (relativeMarks (time p) marks) =
      ∑ word : Fin (stepCount p q) → Bool,
        if position (endpoint p (List.ofFn word)) = position q ∧
            (∀ v ∈ marks, v ∈ (vertices p (List.ofFn word)).dropLast) then
          mass (position p) (List.ofFn word)
        else 0 := by
  classical
  have hlen : markedDuration (time q - marks.foldl (fun _ v ↦ time v) (time p)).toNat
      (relativeMarks (time p) marks) = stepCount p q :=
    markedDuration_relativeMarks hpq horder (fun v hv ↦ ⟨(hwindow v hv).1, (hwindow v hv).2.le⟩)
  unfold markedWordTransition
  rw [← (Equiv.arrowCongr (finCongr hlen.symm) (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun word _ ↦ ?_
  have hword : List.ofFn ((Equiv.arrowCongr (finCongr hlen.symm) (Equiv.refl Bool)) word) = List.ofFn word := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [Equiv.arrowCongr_apply]
  rw [hword]
  have ht : time (endpoint p (List.ofFn word)) = time q := by
    rw [time_endpoint, List.length_ofFn, time_add_stepCount hpq]
  have hmarks := walkThrough_relativeMarks_iff (p := p) (word := List.ofFn word)
    horder (fun v hv ↦ ht ▸ hwindow v hv)
  have hcond : (walkThrough (position p) (List.ofFn word) (relativeMarks (time p) marks) ∧
      walkEnd (position p) (List.ofFn word) = position q) ↔
      (position (endpoint p (List.ofFn word)) = position q ∧
        ∀ v ∈ marks, v ∈ (vertices p (List.ofFn word)).dropLast) := by
    rw [hmarks, walkEnd_eq_position_endpoint, and_comm]
  exact ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- A constrained walk expectation at fixed absolute marked sites is the corresponding
marked transition. Each marked site is required to occur among the departures. -/
theorem reflectedMarkedTransition_eq_sum_departureMarks (a : ℝ) {p q : Site}
    (hpq : time p ≤ time q) {marks : List Site}
    (horder : marks.Pairwise (fun u v ↦ time u < time v))
    (hwindow : ∀ v ∈ marks, time p ≤ time v ∧ time v < time q) :
    reflectedMarkedTransition a (time q - marks.foldl (fun _ v ↦ time v) (time p)).toNat
        (position p) (position q) (relativeMarks (time p) marks) =
      ∑ word : Fin (stepCount p q) → Bool,
        if position (endpoint p (List.ofFn word)) = position q ∧
            (∀ v ∈ marks, v ∈ (vertices p (List.ofFn word)).dropLast) then
          wordMass .reflected (position p) (List.ofFn word) *
            prefixWeight (fun v ↦ if position v = 0 then a else 1) p (List.ofFn word)
        else 0 := by
  simpa only [reflectedMarkedTransition, tiltedWordMass, prefixWeight_wall_factor, wallDepartures_eq_count] using
    markedWordTransition_eq_sum_departureMarks (tiltedWordMass a) hpq horder hwindow

theorem walkMarkedTransition_eq_sum_departureMarks (kind : WalkKind) {p q : Site}
    (hpq : time p ≤ time q) {marks : List Site}
    (horder : marks.Pairwise (fun u v ↦ time u < time v))
    (hwindow : ∀ v ∈ marks, time p ≤ time v ∧ time v < time q) :
    walkMarkedTransition kind (time q - marks.foldl (fun _ v ↦ time v) (time p)).toNat
        (position p) (position q) (relativeMarks (time p) marks) =
      ∑ word : Fin (stepCount p q) → Bool,
        if position (endpoint p (List.ofFn word)) = position q ∧
            (∀ v ∈ marks, v ∈ (vertices p (List.ofFn word)).dropLast) then
          wordMass kind (position p) (List.ofFn word)
        else 0 :=
  markedWordTransition_eq_sum_departureMarks (wordMass kind) hpq horder hwindow

theorem reflectedTiltedTransition_succ (m : ℝ) (n : ℕ) (i j : ℤ) :
    reflectedTiltedTransition m (n + 1) i j =
      ((if i = 0 then m else 1) * stepMass .reflected i true) *
          reflectedTiltedTransition m n (i + 1) j +
        ((if i = 0 then m else 1) * stepMass .reflected i false) *
          reflectedTiltedTransition m n (i - 1) j := by
  have hmass (b : Bool) (word : List Bool) :
      wordMass .reflected i (b :: word) * m ^ (walkPositions i (b :: word)).dropLast.count 0 =
        ((if i = 0 then m else 1) * stepMass .reflected i b) *
          (wordMass .reflected (i + if b then 1 else -1) word *
            m ^ (walkPositions (i + if b then 1 else -1) word).dropLast.count 0) := by
    rw [wordMass, count_dropLast_walkPositions_cons, pow_add]
    by_cases hi : i = 0
    · simp [hi]
      ring
    · simp [hi, mul_assoc]
  rw [reflectedTiltedTransition,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ, walkEnd, hmass, reflectedTiltedTransition, Finset.mul_sum,
    mul_ite, ← sub_eq_add_neg]

theorem reflectedTiltedTransition_succ_wall (m : ℝ) (n : ℕ) (j : ℤ) :
    reflectedTiltedTransition m (n + 1) 0 j = m * reflectedTiltedTransition m n 1 j := by
  simp [reflectedTiltedTransition_succ, stepMass]

theorem reflectedTiltedTransition_succ_interior (m : ℝ) (n : ℕ) {i : ℤ} (hi : 0 < i) (j : ℤ) :
    reflectedTiltedTransition m (n + 1) i j =
      (reflectedTiltedTransition m n (i + 1) j + reflectedTiltedTransition m n (i - 1) j) / 2 := by
  rw [reflectedTiltedTransition_succ]
  simp [stepMass, hi, hi.ne']
  ring

@[simp] theorem reflectedTiltedTransition_one (n : ℕ) (i j : ℤ) :
    reflectedTiltedTransition 1 n i j = walkTransitionMass .reflected n i j := by
  simp [reflectedTiltedTransition, walkTransitionMass]

theorem walkPrefixExpectation_eq_reflectedTiltedTransition (m : ℝ) (p q : Site) :
    walkPrefixExpectation .reflected (fun v ↦ if position v = 0 then m else 1) p q =
      reflectedTiltedTransition m (stepCount p q) (position p) (position q) := by
  rw [walkPrefixExpectation_reflected_wall_factor]
  simp only [reflectedTiltedTransition, walkEnd_eq_position_endpoint, wallDepartures_eq_count]

/-- Product of the one-leg masses for the marked transition. The final gap has
length n. -/
@[expose] noncomputable def walkLegProduct (kernel : ℕ → ℤ → ℤ → ℝ) (n : ℕ) (j : ℤ)
    (i : ℤ) : List (ℕ × ℤ) → ℝ
  | [] => kernel n i j
  | (d, z) :: marks => kernel d i z * walkLegProduct kernel n j z marks

theorem walkMarkedTransition_eq_walkLegProduct (kind : WalkKind) (n : ℕ) (i j : ℤ)
    (marks : List (ℕ × ℤ)) :
    walkMarkedTransition kind n i j marks = walkLegProduct (walkTransitionMass kind) n j i marks := by
  induction marks generalizing i with
  | nil => rw [walkMarkedTransition_nil, walkLegProduct]
  | cons mark marks ih =>
    obtain ⟨d, z⟩ := mark
    rw [walkMarkedTransition_cons, walkLegProduct, ih]

theorem reflectedMarkedTransition_eq_walkLegProduct (m : ℝ) (n : ℕ) (i j : ℤ)
    (marks : List (ℕ × ℤ)) :
    reflectedMarkedTransition m n i j marks = walkLegProduct (reflectedTiltedTransition m) n j i marks := by
  induction marks generalizing i with
  | nil => rw [reflectedMarkedTransition_nil, walkLegProduct]
  | cons mark marks ih =>
    obtain ⟨d, z⟩ := mark
    rw [reflectedMarkedTransition_cons, walkLegProduct, ih]

end HalfSpaceKPZ.Polymer
