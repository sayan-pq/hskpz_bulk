module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

/-! # One-letter routing through arbitrary adjacent interlacing rows -/

public section

namespace HalfSpaceKPZ.Polymer

/-- The upper row has length `n+1`; the lower row has length `n`. -/
@[expose] def integralAdjacentInterlaces (n : ℕ) (x y : ℕ → ℤ) : Prop :=
  ∀ j < n, x (j+1) ≤ y j ∧ y j ≤ x j

/-- Adding a box to the lower row preserves its order at the preceding coordinate. -/
@[expose] def integralRowCanInsert (y : ℕ → ℤ) (j : ℕ) : Prop :=
  ∀ i, i+1 = j → y j < y i

/-- Removing a box from the upper row preserves order at the following coordinate. -/
@[expose] def integralRowCanRemove (n : ℕ) (x : ℕ → ℤ) (j : ℕ) : Prop :=
  j < n → x (j+1) < x j

/-- Modify the designated coordinate by an integral amount. -/
@[expose] def integralRowModify (x : ℕ → ℤ) (j : ℕ) (d : ℤ) (i : ℕ) : ℤ :=
  if i = j then x i+d else x i

/-- A lower row can stay fixed when the letter starts at the upper row. -/
@[expose] def integralLowerRowModify {n : ℕ} (y : ℕ → ℤ) (j : Option (Fin n)) (d : ℤ) : ℕ → ℤ :=
  j.elim y (fun i ↦ integralRowModify y i.val d)

@[simp] theorem integralLowerRowModify_none {n : ℕ} (y : ℕ → ℤ) (d : ℤ) :
    integralLowerRowModify y (none : Option (Fin n)) d = y := rfl

@[simp] theorem integralLowerRowModify_some {n : ℕ} (y : ℕ → ℤ) (i : Fin n) (d : ℤ) :
    integralLowerRowModify y (some i) d = integralRowModify y i.val d := rfl

@[simp] theorem integralRowModify_same (x : ℕ → ℤ) (j : ℕ) (d : ℤ) :
    integralRowModify x j d j = x j+d := by simp [integralRowModify]

@[simp] theorem integralRowModify_of_ne (x : ℕ → ℤ) {i j : ℕ} (h : i ≠ j) (d : ℤ) :
    integralRowModify x j d i = x i := by simp [integralRowModify,h]

theorem integralRowModify_cancel (x : ℕ → ℤ) (i : ℕ) (d : ℤ) :
    integralRowModify (integralRowModify x i d) i (-d) = x := by
  funext j
  by_cases h : j = i <;> simp [integralRowModify,h]

/-- The forward increment remains at the corresponding upper coordinate
on a saturated wall and otherwise moves right by one place. -/
@[expose] def integralAdjacentRoute {n : ℕ} (x y : ℕ → ℤ) : Option (Fin n) → Fin (n+1)
  | none => 0
  | some i => if x i.val = y i.val then i.castSucc else i.succ

/-- The visible removed coordinate recovers the previous-row route. -/
@[expose] def integralAdjacentUnroute {n : ℕ} (x y : ℕ → ℤ) (j : Fin (n+1)) : Option (Fin n) :=
  if h : j.val < n ∧ x j.val = y j.val then some ⟨j.val,h.1⟩
  else if h : 0 < j.val then some ⟨j.val-1,by have := j.isLt; omega⟩ else none

/-- Forward routing preserves both adjacent interlacing inequalities. -/
theorem integralAdjacentRoute_interlaces {n : ℕ} {x y : ℕ → ℤ}
    (hxy : integralAdjacentInterlaces n x y) (j : Option (Fin n))
    (hj : ∀ k, j = some k → integralRowCanInsert y k.val) :
    integralAdjacentInterlaces n (integralRowModify x (integralAdjacentRoute x y j).val 1)
      (integralLowerRowModify y j 1) := by
  intro i hi
  have h := hxy i hi
  cases j with
  | none =>
    change integralRowModify x 0 1 (i+1) ≤ y i ∧ y i ≤ integralRowModify x 0 1 i
    rw [integralRowModify_of_ne x (by omega)]
    refine ⟨h.1,?_⟩
    by_cases h0 : i = 0
    · subst i
      rw [integralRowModify_same]
      omega
    · rw [integralRowModify_of_ne x h0]
      exact h.2
  | some j =>
    have hIns := hj j rfl
    by_cases hEq : x j.val = y j.val
    · simp only [integralAdjacentRoute,integralLowerRowModify_some,hEq,ite_true,Fin.val_castSucc]
      have hPrev : i+1 = j.val → y j.val < y i := hIns i
      by_cases h0 : i = j.val
      · subst i
        simp only [integralRowModify_same,integralRowModify_of_ne x (by omega : j.val+1 ≠ j.val)]
        omega
      · by_cases h1 : i+1 = j.val
        · rw [integralRowModify_of_ne y h0,integralRowModify_of_ne x h0,h1,integralRowModify_same]
          omega
        · simpa only [integralRowModify_of_ne x h0,integralRowModify_of_ne y h0,
            integralRowModify_of_ne x h1] using h
    · simp only [integralAdjacentRoute,integralLowerRowModify_some,hEq,ite_false,Fin.val_succ]
      have hStrict := (hxy j.val j.isLt).2.lt_of_ne (Ne.symm hEq)
      by_cases h0 : i = j.val
      · subst i
        simp only [integralRowModify_same,integralRowModify_of_ne x (by omega : j.val ≠ j.val+1)]
        omega
      · by_cases h1 : i = j.val+1
        · simp only [integralRowModify_of_ne y h0]
          rw [h1,integralRowModify_same,integralRowModify_of_ne x (by omega)]
          rw [h1] at h
          omega
        · simpa only [integralRowModify_of_ne y h0,integralRowModify_of_ne x h1,
            integralRowModify_of_ne x (show i+1 ≠ j.val+1 by omega)] using h

/-- Every visible increment can be subtracted again at its output position. -/
theorem integralAdjacentRoute_canRemove {n : ℕ} {x y : ℕ → ℤ}
    (hxy : integralAdjacentInterlaces n x y) (j : Option (Fin n)) :
    integralRowCanRemove n (integralRowModify x (integralAdjacentRoute x y j).val 1)
      (integralAdjacentRoute x y j).val := by
  cases j with
  | none =>
    intro h
    change 0 < n at h
    change integralRowModify x 0 1 1 < integralRowModify x 0 1 0
    have h' := hxy 0 h
    simp only [Nat.zero_add] at h'
    simp only [integralRowModify_same,integralRowModify_of_ne x (by omega : 1 ≠ 0)]
    omega
  | some j =>
    by_cases hEq : x j.val = y j.val
    · simp only [integralAdjacentRoute,hEq,ite_true,Fin.val_castSucc,integralRowCanRemove]
      intro h
      have h' := hxy j.val h
      simp only [integralRowModify_same,integralRowModify_of_ne x (by omega : j.val+1 ≠ j.val)]
      omega
    · simp only [integralAdjacentRoute,hEq,ite_false,Fin.val_succ,integralRowCanRemove]
      intro h
      have h' := hxy (j.val+1) h
      simp only [integralRowModify_same,integralRowModify_of_ne x (by omega : j.val+1+1 ≠ j.val+1)]
      omega

/-- The reverse rule recovers the incoming route after a forward insertion. -/
theorem integralAdjacentUnroute_route {n : ℕ} {x y : ℕ → ℤ}
    (hxy : integralAdjacentInterlaces n x y) (j : Option (Fin n)) :
    let k := integralAdjacentRoute x y j
    integralAdjacentUnroute (integralRowModify x k.val 1) (integralLowerRowModify y j 1) k = j := by
  cases j with
  | none =>
    change integralAdjacentUnroute (integralRowModify x 0 1) y (0:Fin (n+1)) = none
    unfold integralAdjacentUnroute
    split
    · rename_i hb
      have h := hxy 0 hb.1
      have he := hb.2
      rw [show (0:Fin (n+1)).val = 0 from rfl,integralRowModify_same] at he
      omega
    · simp
  | some j =>
    by_cases hEq : x j.val = y j.val
    · simp only [integralAdjacentRoute,hEq,ite_true,Fin.val_castSucc,integralLowerRowModify_some]
      unfold integralAdjacentUnroute
      have h : j.val < n ∧ integralRowModify x j.val 1 j.val = integralRowModify y j.val 1 j.val :=
        ⟨j.isLt,by simp [hEq]⟩
      simp only [Fin.val_castSucc,dite_eq_left h]
    · simp only [integralAdjacentRoute,hEq,ite_false,Fin.val_succ,integralLowerRowModify_some]
      unfold integralAdjacentUnroute
      split
      · rename_i hb
        have hb' : j.val+1 < n := hb.1
        have h := hxy (j.val+1) hb'
        have he := hb.2
        simp only [Fin.val_succ,integralRowModify_same,
          integralRowModify_of_ne y (by omega : j.val+1 ≠ j.val)] at he
        omega
      · rw [dite_eq_left (show 0 < j.succ.val by simp)]
        congr 2

/-- After a valid visible removal, the recovered lower coordinate routes back
to the original visible coordinate. -/
theorem integralAdjacentRoute_unroute {n : ℕ} {x y : ℕ → ℤ}
    (hxy : integralAdjacentInterlaces n x y) (k : Fin (n+1)) :
    let j := integralAdjacentUnroute x y k
    integralAdjacentRoute (integralRowModify x k.val (-1)) (integralLowerRowModify y j (-1)) j = k := by
  dsimp only
  unfold integralAdjacentUnroute
  split
  · rename_i hk
    simp only [integralAdjacentRoute,integralLowerRowModify_some,integralRowModify_same,hk.2,ite_true]
    apply Fin.ext
    rfl
  · split
    · rename_i hk
      have hPrev : k.val-1 < n := by have := k.isLt; omega
      have hx := (hxy (k.val-1) hPrev).2
      have hNe : integralRowModify x k.val (-1) (k.val-1) ≠
          integralRowModify y (k.val-1) (-1) (k.val-1) := by
        rw [integralRowModify_same,integralRowModify_of_ne x (by omega)]
        omega
      simp only [integralAdjacentRoute,integralLowerRowModify_some,hNe,ite_false]
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    · rename_i hk
      apply Fin.ext
      exact (Nat.eq_zero_of_not_pos hk).symm

/-- Reverse routing preserves the interlacing inequalities after a legal
visible removal. -/
theorem integralAdjacentUnroute_interlaces {n : ℕ} {x y : ℕ → ℤ}
    (hxy : integralAdjacentInterlaces n x y) (k : Fin (n+1))
    (hk : integralRowCanRemove n x k.val) :
    integralAdjacentInterlaces n (integralRowModify x k.val (-1))
      (integralLowerRowModify y (integralAdjacentUnroute x y k) (-1)) := by
  intro i hi
  have h := hxy i hi
  by_cases hEq : k.val < n ∧ x k.val = y k.val
  · simp only [integralAdjacentUnroute,dite_eq_left hEq,integralLowerRowModify_some]
    by_cases h0 : i = k.val
    · subst i
      simp only [integralRowModify_same,integralRowModify_of_ne x (by omega : k.val+1 ≠ k.val)]
      have hs := hk hEq.1
      omega
    · rw [integralRowModify_of_ne y h0,integralRowModify_of_ne x h0]
      by_cases h1 : i+1=k.val
      · rw [h1,integralRowModify_same]
        rw [h1] at h
        omega
      · simpa only [integralRowModify_of_ne x h1] using h
  · by_cases hPos : 0 < k.val
    · simp only [integralAdjacentUnroute,dite_eq_right hEq,dite_eq_left hPos,integralLowerRowModify_some]
      by_cases h0 : i = k.val-1
      · have h1 : i+1=k.val := by omega
        rw [h1,integralRowModify_same,integralRowModify_of_ne x (by omega : i ≠ k.val)]
        rw [show k.val-1 = i from h0.symm,integralRowModify_same]
        rw [h1] at h
        omega
      · rw [integralRowModify_of_ne y h0,integralRowModify_of_ne x (by omega : i+1 ≠ k.val)]
        by_cases h1 : i = k.val
        · rw [h1,integralRowModify_same]
          have hNe : x k.val ≠ y k.val := fun he ↦ hEq ⟨h1 ▸ hi,he⟩
          rw [h1] at h
          omega
        · simpa only [integralRowModify_of_ne x h1] using h
    · simp only [integralAdjacentUnroute,dite_eq_right hEq,dite_eq_right hPos,integralLowerRowModify_none]
      have h0 : k.val = 0 := Nat.eq_zero_of_not_pos hPos
      rw [integralRowModify_of_ne x (by omega : i+1 ≠ k.val)]
      refine ⟨h.1,?_⟩
      by_cases h1 : i = k.val
      · rw [h1,integralRowModify_same]
        have hNe : x k.val ≠ y k.val := fun he ↦ hEq ⟨h1 ▸ hi,he⟩
        rw [h1] at h
        omega
      · simpa only [integralRowModify_of_ne x h1] using h.2

/-- The lower removal found by inverse routing is a legal removal in
the lower row, so the inverse can continue to the next row. -/
theorem integralAdjacentUnroute_canRemove {n : ℕ} {x y : ℕ → ℤ}
    (hxy : integralAdjacentInterlaces n x y) (k : Fin (n+1))
    (hk : integralRowCanRemove n x k.val) :
    ∀ j, integralAdjacentUnroute x y k = some j → j.val+1 < n → y (j.val+1) < y j.val := by
  intro j hj hj'
  unfold integralAdjacentUnroute at hj
  split at hj
  · rename_i hEq
    have hJ : j.val = k.val := congrArg Fin.val (Option.some.inj hj).symm
    rw [hJ] at hj' ⊢
    have hx := hk hEq.1
    have hy := (hxy (k.val+1) hj').2
    omega
  · rename_i hNot
    split at hj
    · rename_i hPos
      have hJ : j.val = k.val-1 := congrArg Fin.val (Option.some.inj hj).symm
      have hNext : j.val+1 = k.val := by omega
      rw [hNext] at hj' ⊢
      have hLeft := (hxy j.val j.isLt).1
      rw [hNext] at hLeft
      have hRight := (hxy k.val hj').2
      have hNe : x k.val ≠ y k.val := fun he ↦ hNot ⟨hj',he⟩
      omega
    · contradiction

end HalfSpaceKPZ.Polymer
