module

public import HalfSpaceKPZ.Polymer.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! # Prefix and terminal weights for the random-walk representation -/

public section

namespace HalfSpaceKPZ.Polymer

/-- The displacement walk associated with an up-right word, including its initial point. -/
@[expose] def walkPositions (i : ℤ) : List Bool → List ℤ
  | [] => [i]
  | b :: bs => i :: walkPositions (i + if b then 1 else -1) bs

theorem vertices_map_position (p : Site) (steps : List Bool) :
    (vertices p steps).map position = walkPositions (position p) steps := by
  induction steps generalizing p with
  | nil => simp [vertices, walkPositions]
  | cons b bs ih => simp [vertices, walkPositions, ih, position_step]

/-- Nonnegative displacement forces the `0 → 1` step at every visit to the wall. -/
theorem first_step_eq_true_at_wall {p : Site} {b : Bool} {bs : List Bool}
    (hp : position p = 0) (h : ∀ v ∈ vertices p (b :: bs), 0 ≤ position v) : b = true := by
  have hstep := h _ (List.mem_cons_of_mem _ (start_mem_vertices (step p b) bs))
  cases b <;> simp [position_step, hp] at hstep ⊢

/-- The product along the path up to, but excluding, its terminal site, as in (2.13). -/
@[expose] def prefixWeight {R : Type*} [Monoid R] (w : Site → R) (p : Site) : List Bool → R
  | [] => 1
  | b :: bs => w p * prefixWeight w (step p b) bs

theorem pathWeight_eq_prefixWeight_mul_end {R : Type*} [Monoid R]
    (w : Site → R) (p : Site) (steps : List Bool) :
    pathWeight w p steps = prefixWeight w p steps * w (endpoint p steps) := by
  induction steps generalizing p with
  | nil => simp [prefixWeight, endpoint]
  | cons b bs ih =>
    rw [pathWeight_cons, ih (step p b), prefixWeight, mul_assoc]
    simp only [endpoint, List.foldl_cons]

/-- Cutting a prefix product at a marked vertex counts the vertex in the second piece. -/
theorem prefixWeight_append {R : Type*} [Monoid R] (w : Site → R) (p : Site)
    (u v : List Bool) :
    prefixWeight w p (u ++ v) = prefixWeight w p u * prefixWeight w (endpoint p u) v := by
  induction u generalizing p with
  | nil => simp [prefixWeight, endpoint]
  | cons b bs ih =>
    rw [List.cons_append, prefixWeight, ih, prefixWeight, mul_assoc]
    simp only [endpoint, List.foldl_cons]

/-- The departing sites occur once each, so the ordered prefix product can be evaluated
over the finite set of sites when taking product moments. -/
theorem prefixWeight_eq_prod_departures {R : Type*} [CommMonoid R] (w : Site → R) (p : Site)
    (word : List Bool) : prefixWeight w p word = ∏ v ∈ (vertices p word).dropLast.toFinset, w v := by
  have hlist (q : Site) (u : List Bool) :
      prefixWeight w q u = ((vertices q u).dropLast.map w).prod := by
    induction u generalizing q with
    | nil => simp [prefixWeight, vertices]
    | cons b bs ih =>
      have hne : vertices (step q b) bs ≠ [] := by cases bs <;> simp [vertices]
      rw [prefixWeight, ih, vertices, List.dropLast_cons_of_ne_nil hne, List.map_cons, List.prod_cons]
  rw [hlist, List.prod_toFinset]
  exact (List.dropLast_sublist _).nodup (vertices_nodup p word)

theorem time_lt_of_mem_departures {p v : Site} {word : List Bool}
    (h : v ∈ (vertices p word).dropLast) : time v < time (endpoint p word) := by
  induction word generalizing p with
  | nil => simp [vertices] at h
  | cons b bs ih =>
    have hne : vertices (step p b) bs ≠ [] := by cases bs <;> simp [vertices]
    rw [vertices, List.dropLast_cons_of_ne_nil hne, List.mem_cons] at h
    rcases h with rfl | hv
    · rw [time_endpoint, List.length_cons]
      omega
    · exact ih hv

/-- The departure at step `d` is the endpoint of the prefix with exactly `d` steps. -/
theorem mem_departures_iff_take {p v : Site} {word : List Bool} :
    v ∈ (vertices p word).dropLast ↔ ∃ d < word.length, endpoint p (word.take d) = v := by
  induction word generalizing p with
  | nil => simp [vertices]
  | cons b bs ih =>
    have hne : vertices (step p b) bs ≠ [] := by cases bs <;> simp [vertices]
    rw [vertices, List.dropLast_cons_of_ne_nil hne, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨d, hd, hv⟩)
      · exact ⟨0, by simp, by simp [endpoint]⟩
      · exact ⟨d + 1, Nat.add_lt_add_right hd 1, by simpa [endpoint, List.take_succ_cons] using hv⟩
    · rintro ⟨d, hd, hv⟩
      cases d with
      | zero => left; simpa [endpoint, eq_comm] using hv
      | succ d =>
        right
        exact ⟨d, Nat.lt_of_succ_lt_succ hd, by simpa [endpoint, List.take_succ_cons] using hv⟩

theorem departures_append (p : Site) (u v : List Bool) :
    (vertices p (u ++ v)).dropLast =
      (vertices p u).dropLast ++ (vertices (endpoint p u) v).dropLast := by
  induction u generalizing p with
  | nil => simp [vertices, endpoint]
  | cons b bs ih =>
    have h₁ : vertices (step p b) (bs ++ v) ≠ [] := by
      cases bs <;> cases v <;> simp [vertices]
    have h₂ : vertices (step p b) bs ≠ [] := by cases bs <;> simp [vertices]
    rw [List.cons_append, vertices, vertices, List.dropLast_cons_of_ne_nil h₁,
      List.dropLast_cons_of_ne_nil h₂, ih (step p b), List.cons_append]
    rfl

theorem prefixWeight_congr {R : Type*} [Monoid R] {w w' : Site → R} {p : Site}
    {word : List Bool} (h : ∀ v ∈ vertices p word, w v = w' v) :
    prefixWeight w p word = prefixWeight w' p word := by
  induction word generalizing p with
  | nil => simp [prefixWeight]
  | cons b bs ih =>
    rw [prefixWeight, prefixWeight, h p (start_mem_vertices p (b :: bs))]
    rw [ih (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))]

theorem prefixWeight_eq_zero_of_mem_of_ne_endpoint {R : Type*} [MonoidWithZero R]
    {w : Site → R} {p v : Site} {word : List Bool} (hv : v ∈ vertices p word)
    (hne : v ≠ endpoint p word) (hzero : w v = 0) : prefixWeight w p word = 0 := by
  induction word generalizing p with
  | nil =>
    have : v = p := by simpa [vertices] using hv
    exact False.elim (hne this)
  | cons b bs ih =>
    rw [prefixWeight]
    rcases List.mem_cons.mp hv with rfl | htail
    · rw [hzero, zero_mul]
    · rw [ih htail hne, mul_zero]

/-- The endpoint-restricted sum with the terminal weight omitted. -/
@[expose] def prefixPartition {R : Type*} [CommSemiring R] (w : Site → R) (p q : Site) : R :=
  ∑ word : Fin (stepCount p q) → Bool,
    if endpoint p (List.ofFn word) = q then prefixWeight w p (List.ofFn word) else 0

/-- The terminal weight is common to all paths contributing to the partition sum. -/
theorem partition_eq_prefixPartition_mul_end {R : Type*} [CommSemiring R]
    (w : Site → R) (p q : Site) : partition w p q = prefixPartition w p q * w q := by
  rw [partition, prefixPartition, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro word _
  by_cases h : endpoint p (List.ofFn word) = q
  · simp [h, pathWeight_eq_prefixWeight_mul_end]
  · simp [h]

theorem prefixWeight_mul {R : Type*} [CommMonoid R] (v w : Site → R) (p : Site)
    (steps : List Bool) :
    prefixWeight (fun z ↦ v z * w z) p steps = prefixWeight v p steps * prefixWeight w p steps := by
  induction steps generalizing p with
  | nil => simp [prefixWeight]
  | cons b bs ih =>
    simp only [prefixWeight, ih]
    ac_rfl

theorem prefixWeight_const {R : Type*} [Monoid R] (c : R) (p : Site) (steps : List Bool) :
    prefixWeight (fun _ ↦ c) p steps = c ^ steps.length := by
  induction steps generalizing p with
  | nil => simp [prefixWeight]
  | cons b bs ih => simp [prefixWeight, ih, pow_succ']

/-- Count departures from the diagonal without counting a terminal visit. -/
def wallDepartures (p : Site) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if position p = 0 then 1 else 0) + wallDepartures (step p b) bs

theorem wallDepartures_le_length (p : Site) (steps : List Bool) :
    wallDepartures p steps ≤ steps.length := by
  induction steps generalizing p with
  | nil => simp [wallDepartures]
  | cons b bs ih =>
    have h := ih (step p b)
    simp only [wallDepartures, List.length_cons]
    split <;> omega

theorem wallDepartures_eq_count (p : Site) (word : List Bool) :
    wallDepartures p word = (walkPositions (position p) word).dropLast.count 0 := by
  induction word generalizing p with
  | nil => simp [wallDepartures, walkPositions]
  | cons b bs ih =>
    have hne : walkPositions (position (step p b)) bs ≠ [] := by
      cases bs <;> simp [walkPositions]
    rw [wallDepartures, walkPositions, ← position_step, List.dropLast_cons_of_ne_nil hne,
      List.count_cons, ← ih]
    by_cases h : position p = 0 <;> simp [h, Nat.add_comm]

theorem prefixWeight_wall_factor {R : Type*} [Monoid R] (m : R) (p : Site) (word : List Bool) :
    prefixWeight (fun v ↦ if position v = 0 then m else 1) p word = m ^ wallDepartures p word := by
  induction word generalizing p with
  | nil => simp [prefixWeight, wallDepartures]
  | cons b bs ih =>
    simp only [prefixWeight, wallDepartures, ih, pow_add]
    split <;> simp

/-- On an admissible reflected path the probability of a boundary departure is one.
Every other departure contributes the simple-walk probability `c` (normally `1/2`). -/
theorem prefixWeight_reflected_departure {R : Type*} [Monoid R] (c : R)
    (p : Site) (steps : List Bool) :
    prefixWeight (fun z ↦ if position z = 0 then 1 else c) p steps =
      c ^ (steps.length - wallDepartures p steps) := by
  induction steps generalizing p with
  | nil => simp [prefixWeight, wallDepartures]
  | cons b bs ih =>
    have hle := wallDepartures_le_length (step p b) bs
    by_cases h : position p = 0
    · simp only [prefixWeight, wallDepartures, ite_eq_left h, one_mul, ih, List.length_cons]
      congr 1
      omega
    · simp only [prefixWeight, wallDepartures, ite_eq_right h, zero_add, ih, List.length_cons]
      rw [← pow_succ']
      congr 1
      omega

theorem prefixPartition_const_mul {R : Type*} [CommSemiring R] (w : Site → R) (c : R)
    (p q : Site) :
    prefixPartition (fun v ↦ c * w v) p q = c ^ stepCount p q * prefixPartition w p q := by
  simp only [prefixPartition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro word _
  by_cases h : endpoint p (List.ofFn word) = q
  · simp [h, prefixWeight_mul (fun _ ↦ c) w, prefixWeight_const]
  · simp [h]

/-- The deterministic rescaling in (2.13)–(2.14). The departure probability times the site's
weight scale is `c`. The terminal normalization times the terminal site's scale is `c²`.
The endpoint-restricted prefix sum keeps the terminal weight outside the walk expectation. -/
theorem rescaled_partition_eq_walkPrefix_mul_end {R : Type*} [CommSemiring R]
    (w departure scale : Site → R) (p q : Site) (c terminalNorm : R)
    (hdeparture : ∀ v, departure v * scale v = c)
    (hterminal : terminalNorm * scale q = c ^ 2) :
    c ^ (stepCount p q + 2) * partition w p q =
      terminalNorm * prefixPartition (fun v ↦ departure v * (scale v * w v)) p q *
        (scale q * w q) := by
  have hweights : (fun v ↦ departure v * (scale v * w v)) = fun v ↦ c * w v := by
    funext v
    rw [← mul_assoc, hdeparture]
  rw [hweights, prefixPartition_const_mul, partition_eq_prefixPartition_mul_end, pow_add]
  rw [← hterminal]
  ac_rfl

/-- The algebraic weights in (2.13)–(2.14), before identifying the prefix sum with a walk law.
Use `wall = ∅` in the full and killed cases and the diagonal in the Robin case. -/
theorem rescaled_partition_eq_normalized_walkPrefix_mul_end (w : Site → ℝ)
    (p q : EvenSite) (N : ℝ) (hN : 0 ≤ N) (hpq : time p ≤ time q)
    (wall : Site → Prop) [DecidablePred wall] :
    let V : Site → ℝ := fun v ↦ (if wall v then Real.sqrt N else 2 * Real.sqrt N) * w v
    N ^ (stepCount p q / 2 + 1) * partition w p q =
      (if wall q then Real.sqrt N else Real.sqrt N / 2) *
        prefixPartition (fun v ↦ (if wall v then 1 else 1 / 2) * V v) p q * V q := by
  obtain ⟨k, hk⟩ := even_stepCount p q hpq
  have hlength : stepCount p q + 2 = 2 * (k + 1) := by omega
  have hhalf : stepCount p q / 2 = k := by omega
  have hpow : Real.sqrt N ^ (stepCount p q + 2) = N ^ (stepCount p q / 2 + 1) := by
    rw [hlength, hhalf, pow_mul, Real.sq_sqrt hN]
  dsimp only
  rw [← hpow]
  apply rescaled_partition_eq_walkPrefix_mul_end
  · intro v
    by_cases h : wall v <;> simp [h]
  · by_cases h : wall q <;> simp [h] <;> ring

end HalfSpaceKPZ.Polymer
