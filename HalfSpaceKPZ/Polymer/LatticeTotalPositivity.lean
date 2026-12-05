module

public import HalfSpaceKPZ.Polymer.Lattice
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # The two-path meeting involution for lattice polymers -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

@[expose] def swapAtFirstMeeting (p q : Site) (u v : List Bool) : List Bool × List Bool :=
  if p = q then (v,u) else
    match u,v with
    | b :: u', c :: v' =>
      let r := swapAtFirstMeeting (step p b) (step q c) u' v'
      (b :: r.1,c :: r.2)
    | _,_ => (u,v)
termination_by u.length

@[simp] private theorem swapAtFirstMeeting_same (p : Site) (u v : List Bool) :
    swapAtFirstMeeting p p u v = (v,u) := by
  cases u <;> cases v <;> simp [swapAtFirstMeeting]

theorem swapAtFirstMeeting_lengths (p q : Site) (u v : List Bool) (hlen : u.length = v.length) :
    (swapAtFirstMeeting p q u v).1.length = u.length ∧
      (swapAtFirstMeeting p q u v).2.length = v.length := by
  induction u generalizing p q v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp hlen.symm
    subst v
    simp [swapAtFirstMeeting]
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      by_cases he : p = q
      · simp [he, hlen]
      · have hh := ih (step p a) (step q b) v (by simpa using hlen)
        simp [swapAtFirstMeeting, he, hh.1, hh.2]

theorem swapAtFirstMeeting_involutive (p q : Site) (u v : List Bool) :
    let r := swapAtFirstMeeting p q u v
    swapAtFirstMeeting p q r.1 r.2 = (u,v) := by
  induction u generalizing p q v with
  | nil =>
    by_cases he : p = q <;> cases v <;> simp [swapAtFirstMeeting, he]
  | cons a u ih =>
    by_cases he : p = q
    · subst q; simp
    · cases v with
      | nil => simp [swapAtFirstMeeting, he]
      | cons b v =>
        have hh := ih (step p a) (step q b) v
        simp only [swapAtFirstMeeting, he, ite_false]
        exact congrArg (fun r : List Bool × List Bool ↦ (a :: r.1,b :: r.2)) hh

theorem swapAtFirstMeeting_weight (w : Site → ℝ) (p q : Site) (u v : List Bool) :
    let r := swapAtFirstMeeting p q u v
    pathWeight w p r.1 * pathWeight w q r.2 = pathWeight w p u * pathWeight w q v := by
  induction u generalizing p q v with
  | nil =>
    by_cases he : p = q <;> cases v <;> simp [swapAtFirstMeeting, he, mul_comm]
  | cons a u ih =>
    by_cases he : p = q
    · subst q; simp [mul_comm]
    · cases v with
      | nil => simp [swapAtFirstMeeting, he]
      | cons b v =>
        have hh := ih (step p a) (step q b) v
        simp only [swapAtFirstMeeting, he, ite_false, pathWeight_cons]
        dsimp only at hh
        rw [mul_mul_mul_comm, hh, ← mul_mul_mul_comm]

theorem position_step_le_of_time_eq_of_lt {p q : Site} (ht : time p = time q)
    (hp : position p < position q) (a b : Bool) :
    position (step p a) ≤ position (step q b) := by
  rw [position_step, position_step]
  cases a <;> cases b <;> simp [position, time] at ht hp ⊢ <;> omega

theorem swapAtFirstMeeting_endpoints {p q : Site} {u v : List Bool}
    (ht : time p = time q) (hp : position p ≤ position q) (hlen : u.length = v.length)
    (hcross : position (endpoint q v) ≤ position (endpoint p u)) :
    let r := swapAtFirstMeeting p q u v
    endpoint p r.1 = endpoint q v ∧ endpoint q r.2 = endpoint p u := by
  induction u generalizing p q v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp hlen.symm
    subst v
    have hpos : position p = position q := by
      exact le_antisymm hp hcross
    have he : p = q := by
      rw [← time_position_coordinates p, ← time_position_coordinates q, ht, hpos]
    simp [he]
  | cons a u ih =>
    by_cases he : p = q
    · subst q; simp
    · cases v with
      | nil => simp at hlen
      | cons b v =>
        have hstrict : position p < position q := by
          refine lt_of_le_of_ne hp fun hpos ↦ he ?_
          rw [← time_position_coordinates p, ← time_position_coordinates q, ht, hpos]
        have hb : time (step p a) = time (step q b) := by rw [time_step,time_step,ht]
        have hp' := position_step_le_of_time_eq_of_lt ht hstrict a b
        change position (endpoint (step q b) v) ≤ position (endpoint (step p a) u) at hcross
        have hh := ih hb hp' (by simpa using hlen) hcross
        simp only [swapAtFirstMeeting, he, ite_false]
        exact hh

abbrev LatticeWord (m : ℕ) := Fin m → Bool

@[expose] def wordFromList {m : ℕ} (u : List Bool) (h : u.length = m) : LatticeWord m :=
  fun i ↦ u[i.val]'(by rw [h]; exact i.isLt)

@[simp] theorem ofFn_wordFromList {m : ℕ} (u : List Bool) (h : u.length = m) :
    List.ofFn (wordFromList u h) = u := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp [wordFromList]

@[expose] def swapWordPair {m : ℕ} (p q : Site) (w : LatticeWord m × LatticeWord m) : LatticeWord m × LatticeWord m :=
  let r := swapAtFirstMeeting p q (List.ofFn w.1) (List.ofFn w.2)
  let h := swapAtFirstMeeting_lengths p q (List.ofFn w.1) (List.ofFn w.2) (by simp)
  (wordFromList r.1 (h.1.trans List.length_ofFn),
    wordFromList r.2 (h.2.trans List.length_ofFn))

theorem swapWordPair_injective {m : ℕ} (p q : Site) :
    Function.Injective (swapWordPair (m := m) p q) := by
  apply Function.Involutive.injective
  intro r
  apply Prod.ext <;> apply List.ofFn_injective
  · have h := swapAtFirstMeeting_involutive p q (List.ofFn r.1) (List.ofFn r.2)
    unfold swapWordPair
    dsimp only
    simp only [ofFn_wordFromList]
    exact congrArg Prod.fst h
  · have h := swapAtFirstMeeting_involutive p q (List.ofFn r.1) (List.ofFn r.2)
    unfold swapWordPair
    dsimp only
    simp only [ofFn_wordFromList]
    exact congrArg Prod.snd h

theorem swapWordPair_weight {m : ℕ} (w : Site → ℝ) (p q : Site) (r : LatticeWord m × LatticeWord m) :
    pathWeight w p (List.ofFn (swapWordPair p q r).1) * pathWeight w q (List.ofFn (swapWordPair p q r).2) =
      pathWeight w p (List.ofFn r.1) * pathWeight w q (List.ofFn r.2) := by
  simpa only [swapWordPair, ofFn_wordFromList] using
    swapAtFirstMeeting_weight w p q (List.ofFn r.1) (List.ofFn r.2)

theorem swapWordPair_endpoints {m : ℕ} {p q : Site}
    (ht : time p = time q) (hp : position p ≤ position q) {r : LatticeWord m × LatticeWord m}
    (hcross : position (endpoint q (List.ofFn r.2)) ≤ position (endpoint p (List.ofFn r.1))) :
    endpoint p (List.ofFn (swapWordPair p q r).1) = endpoint q (List.ofFn r.2) ∧
      endpoint q (List.ofFn (swapWordPair p q r).2) = endpoint p (List.ofFn r.1) := by
  simpa only [swapWordPair, ofFn_wordFromList] using
    swapAtFirstMeeting_endpoints ht hp (by simp) hcross

private def pairPathWeight {m : ℕ} (w : Site → ℝ) (p q : Site) (r : LatticeWord m × LatticeWord m) : ℝ :=
  pathWeight w p (List.ofFn r.1) * pathWeight w q (List.ofFn r.2)

private def endpointPairs {m : ℕ} (p q a b : Site) : Finset (LatticeWord m × LatticeWord m) :=
  Finset.univ.filter fun r ↦ endpoint p (List.ofFn r.1) = a ∧ endpoint q (List.ofFn r.2) = b

private theorem partition_mul_eq_sum_pairs (w : Site → ℝ) (p q a b : Site)
    (hl : stepCount p a = stepCount q b) :
    partition w p a * partition w q b =
      ∑ r ∈ endpointPairs (m := stepCount p a) p q a b, pairPathWeight w p q r := by
  unfold partition
  rw [← hl, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ, endpointPairs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h₁ : endpoint p (List.ofFn r.1) = a <;>
    by_cases h₂ : endpoint q (List.ofFn r.2) = b <;> simp [h₁, h₂, pairPathWeight]

/-- For common start and end times, ordered endpoints give a nonnegative
two-by-two minor of the lattice partition kernel. The comparison pairs every
crossed path pair with its weight-preserving first-meeting tail swap. -/
theorem partition_twoByTwo_totalPositive {w : Site → ℝ} (hw : ∀ p, 0 ≤ w p)
    {p₁ p₂ q₁ q₂ : Site} (hp : time p₁ = time p₂) (hq : time q₁ = time q₂)
    (hpo : position p₁ ≤ position p₂) (hqo : position q₁ ≤ position q₂) :
    partition w p₁ q₂ * partition w p₂ q₁ ≤ partition w p₁ q₁ * partition w p₂ q₂ := by
  have h₁ : stepCount p₁ q₂ = stepCount p₂ q₁ := by simp [stepCount, hp, hq]
  have h₂ : stepCount p₁ q₁ = stepCount p₂ q₂ := by simp [stepCount, hp, hq]
  have hm : stepCount p₁ q₂ = stepCount p₁ q₁ := by simp [stepCount, hq]
  rw [partition_mul_eq_sum_pairs _ _ _ _ _ h₁, partition_mul_eq_sum_pairs _ _ _ _ _ h₂, hm]
  apply Finset.sum_le_sum_of_injOn (swapWordPair p₁ p₂)
  · exact (swapWordPair_injective p₁ p₂).injOn
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    have ⟨ha, hb⟩ : endpoint p₁ (List.ofFn r.1) = q₂ ∧ endpoint p₂ (List.ofFn r.2) = q₁ :=
      (Finset.mem_filter.mp hr).2
    have hend := swapWordPair_endpoints hp hpo (r := r) (by rwa [ha, hb])
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hend.1.trans hb, hend.2.trans ha⟩
  · intro r _
    exact (swapWordPair_weight w p₁ p₂ r).symm.le
  · intro r _ _
    unfold pairPathWeight pathWeight
    apply mul_nonneg <;> apply List.prod_nonneg <;> intro a ha <;>
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha <;> exact hw v

end HalfSpaceKPZ.Polymer
