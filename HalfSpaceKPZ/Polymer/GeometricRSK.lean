module

public import HalfSpaceKPZ.Polymer.GeometricRSKLocal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Permutation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The geometric RSK insertion on rectangular arrays -/

public section
 
open Filter MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def boundaryArrayMove {I : Type*} [DecidableEq I] (prev cell : I)
    (h : prev ≠ cell) : (I → PositiveWeight) ≃ (I → PositiveWeight) where
  toFun w := Function.update w cell (grskBoundaryMove (w prev) (w cell))
  invFun w := Function.update w cell ((grskBoundaryMove (w prev)).symm (w cell))
  left_inv w := by
    funext i
    by_cases hi : i = cell
    · subst i
      simp [h]
    · simp [hi]
  right_inv w := by
    funext i
    by_cases hi : i = cell
    · subst i
      simp [h]
    · simp [hi]

@[expose] noncomputable def squareArrayMove {I : Type*} [DecidableEq I] (nw ne sw se : I)
    (hne : ne ≠ nw) (hne' : ne ≠ se) (hsw : sw ≠ nw) (hsw' : sw ≠ se)
    (hdiag : nw ≠ se) : (I → PositiveWeight) ≃ (I → PositiveWeight) := by
  let read (w : I → PositiveWeight) : GRSKSquare := ⟨w nw, w ne, w sw, w se⟩
  let write (w : I → PositiveWeight) (x : GRSKSquare) :=
    Function.update (Function.update w nw x.nw) se x.se
  have hread (w : I → PositiveWeight) (x : GRSKSquare) (hb : x.ne = w ne) (hc : x.sw = w sw) :
      read (write w x) = x := by
    apply GRSKSquare.ext
    · simp [read, write, hdiag]
    · simp [read, write, hne, hne', hb]
    · simp [read, write, hsw, hsw', hc]
    · simp [read, write]
  have hwrite (w : I → PositiveWeight) (x : GRSKSquare) :
      write (write w x) (read w) = w := by
    funext i
    by_cases h : i = se
    · subst i
      simp [write, read]
    by_cases h' : i = nw
    · subst i
      simp [write, read, hdiag]
    · simp [write, h, h']
  have hneInv (x : GRSKSquare) : (grskSquareMove.symm x).ne = x.ne := by
    simpa only [grskSquareMove_ne, Equiv.apply_symm_apply] using
      (grskSquareMove_ne (grskSquareMove.symm x)).symm
  have hswInv (x : GRSKSquare) : (grskSquareMove.symm x).sw = x.sw := by
    simpa only [grskSquareMove_sw, Equiv.apply_symm_apply] using
      (grskSquareMove_sw (grskSquareMove.symm x)).symm
  refine
    { toFun := fun w ↦ write w (grskSquareMove (read w))
      invFun := fun w ↦ write w (grskSquareMove.symm (read w))
      left_inv := ?_
      right_inv := ?_ }
  · intro w
    change write (write w (grskSquareMove (read w))) (grskSquareMove.symm
      (read (write w (grskSquareMove (read w))))) = w
    rw [hread w (grskSquareMove (read w)) (grskSquareMove_ne _) (grskSquareMove_sw _),
      Equiv.symm_apply_apply, hwrite]
  · intro w
    change write (write w (grskSquareMove.symm (read w))) (grskSquareMove
      (read (write w (grskSquareMove.symm (read w))))) = w
    rw [hread w (grskSquareMove.symm (read w)) (hneInv _) (hswInv _),
      Equiv.apply_symm_apply, hwrite]

/-- Strictly positive arrays on a finite rectangle. -/
abbrev GRSKRectangle (m n : ℕ) := (Fin m × Fin n) → PositiveWeight

@[expose] def previousIndex {n : ℕ} (j : Fin n) : Fin n :=
  ⟨j.val - 1, (Nat.sub_le ..).trans_lt j.isLt⟩

theorem previousIndex_ne {n : ℕ} {j : Fin n} (h : j.val ≠ 0) : previousIndex j ≠ j := by
  intro hj
  have hh := congrArg Fin.val hj
  change j.val - 1 = j.val at hh
  omega

/-- A geometric RSK local transformation at a specified cell. An interior
cell uses its northwest square. An edge cell uses its preceding neighbor. -/
@[expose] noncomputable def grskLocalMove {m n : ℕ} (i : Fin m) (j : Fin n) : GRSKRectangle m n ≃ GRSKRectangle m n :=
  if hi : i.val = 0 then
    if hj : j.val = 0 then Equiv.refl _ else
      boundaryArrayMove (i, previousIndex j) (i, j) (fun h ↦ previousIndex_ne hj (congrArg Prod.snd h))
  else if hj : j.val = 0 then
    boundaryArrayMove (previousIndex i, j) (i, j) (fun h ↦ previousIndex_ne hi (congrArg Prod.fst h))
  else
    squareArrayMove (previousIndex i, previousIndex j) (previousIndex i, j) (i, previousIndex j) (i, j)
      (fun h ↦ previousIndex_ne hj (congrArg Prod.snd h).symm)
      (fun h ↦ previousIndex_ne hi (congrArg Prod.fst h))
      (fun h ↦ previousIndex_ne hi (congrArg Prod.fst h).symm)
      (fun h ↦ previousIndex_ne hj (congrArg Prod.snd h))
      (fun h ↦ previousIndex_ne hi (congrArg Prod.fst h))

/-- Sum of the north and west entries, with zero data outside the rectangle
and the value one at the northwest corner. -/
@[expose] def grskIncoming {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) : ℝ :=
  if i.val = 0 then
    if j.val = 0 then 1 else (w (i, previousIndex j)).val
  else if j.val = 0 then (w (previousIndex i, j)).val
  else (w (previousIndex i, j)).val + (w (i, previousIndex j)).val

theorem grskIncoming_pos {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    0 < grskIncoming w i j := by
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
    simp only [grskIncoming, hi, hj, ite_false, ite_true]
  · exact one_pos
  · exact (w _).property
  · exact (w _).property
  · exact add_pos (w _).property (w _).property

theorem grskLocalMove_se {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    (grskLocalMove i j w (i, j)).val = (w (i, j)).val * grskIncoming w i j := by
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [grskLocalMove, grskIncoming, hi, hj]
  · simp only [grskLocalMove, grskIncoming, hi, hj, dite_eq_left, ite_false, ite_true]
    change (Function.update w (i, j) (grskBoundaryMove (w _) (w _)) (i, j)).val = _
    simp
  · simp only [grskLocalMove, grskIncoming, hi, hj, dite_eq_left, ite_false]
    change (Function.update w (i, j) (grskBoundaryMove (w _) (w _)) (i, j)).val = _
    simp
  · simp only [grskLocalMove, grskIncoming, hi, hj, ite_false]
    change (Function.update (Function.update w (previousIndex i, previousIndex j) _) (i, j)
      (grskSquareMove ⟨w _, w _, w _, w _⟩).se (i, j)).val = _
    simp

theorem grskLocalMove_nw {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n)
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    (grskLocalMove i j w (previousIndex i, previousIndex j)).val =
      (w (previousIndex i, j)).val * (w (i, previousIndex j)).val /
        ((w (previousIndex i, previousIndex j)).val * grskIncoming w i j) := by
  have hp : (previousIndex i, previousIndex j) ≠ (i, j) :=
    fun h ↦ previousIndex_ne hi (congrArg Prod.fst h)
  simp only [grskLocalMove, grskIncoming, hi, hj, ite_false]
  change (Function.update (Function.update w (previousIndex i, previousIndex j)
    (grskSquareMove ⟨w _, w _, w _, w _⟩).nw) (i, j) _ (previousIndex i, previousIndex j)).val = _
  simp [Function.update_of_ne hp]

theorem grskLocalMove_of_ne {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n)
    (p : Fin m × Fin n) (hse : p ≠ (i, j)) (hnw : p ≠ (previousIndex i, previousIndex j)) :
    grskLocalMove i j w p = w p := by
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [grskLocalMove, hi, hj]
  · simp only [grskLocalMove, hi, hj, dite_eq_left]
    exact Function.update_of_ne hse _ _
  · simp only [grskLocalMove, hi, hj, dite_eq_left]
    exact Function.update_of_ne hse _ _
  · simp only [grskLocalMove, hi, hj]
    change Function.update (Function.update w (previousIndex i, previousIndex j) _) (i, j) _ p = _
    rw [Function.update_of_ne hse, Function.update_of_ne hnw]

/-- The local moves at a new cell proceed along its northwest diagonal,
starting at the newly inserted southeast cell. -/
@[expose] noncomputable def grskInsert {m n : ℕ} (i : Fin m) (j : Fin n) : GRSKRectangle m n ≃ GRSKRectangle m n :=
  (List.range (min i.val j.val + 1)).foldl
    (fun A k ↦ A.trans (grskLocalMove
      ⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩
      ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩))
    (Equiv.refl _)

/-- Rectangular geometric RSK by iterating the insertions in row-major order.
The equivalence composes the inverses in reverse order. -/
noncomputable def geometricRSKRectangle (m n : ℕ) : GRSKRectangle m n ≃ GRSKRectangle m n :=
  (List.finRange m).foldl
    (fun T i ↦ (List.finRange n).foldl (fun U j ↦ U.trans (grskInsert i j)) T)
    (Equiv.refl _)

/-- Transposition exchanges row and column indices without changing weights. -/
@[expose] def grskTranspose {m n : ℕ} (w : GRSKRectangle m n) : GRSKRectangle n m :=
  fun p ↦ w p.swap

private theorem grskTranspose_update {m n : ℕ} (w : GRSKRectangle m n) (p : Fin m × Fin n)
    (v : PositiveWeight) :
    grskTranspose (Function.update w p v) = Function.update (grskTranspose w) p.swap v := by
  funext i
  by_cases h : i = p.swap
  · subst i
    simp [grskTranspose]
  · have h' : i.swap ≠ p := fun hp ↦ h (by simpa only [Prod.swap_swap] using congrArg Prod.swap hp)
    simp [grskTranspose, Function.update_of_ne h, Function.update_of_ne h']

private theorem grskTranspose_boundaryArrayMove {m n : ℕ} (w : GRSKRectangle m n)
    {p q : Fin m × Fin n} (h : p ≠ q) (h' : p.swap ≠ q.swap) :
    grskTranspose (boundaryArrayMove p q h w) = boundaryArrayMove p.swap q.swap h' (grskTranspose w) := by
  change grskTranspose (Function.update w q (grskBoundaryMove (w p) (w q))) =
    Function.update (grskTranspose w) q.swap (grskBoundaryMove ((grskTranspose w) p.swap) ((grskTranspose w) q.swap))
  rw [grskTranspose_update]
  simp only [grskTranspose, Prod.swap_swap]

private theorem grskTranspose_squareArrayMove {m n : ℕ} (w : GRSKRectangle m n)
    {a b c d : Fin m × Fin n}
    (hb : b ≠ a) (hb' : b ≠ d) (hc : c ≠ a) (hc' : c ≠ d) (hd : a ≠ d)
    (hcb : c.swap ≠ a.swap) (hcb' : c.swap ≠ d.swap) (hbc : b.swap ≠ a.swap)
    (hbc' : b.swap ≠ d.swap) (hd' : a.swap ≠ d.swap) :
    grskTranspose (squareArrayMove a b c d hb hb' hc hc' hd w) =
      squareArrayMove a.swap c.swap b.swap d.swap hcb hcb' hbc hbc' hd' (grskTranspose w) := by
  let X : GRSKSquare := ⟨w a, w b, w c, w d⟩
  let Y : GRSKSquare := ⟨w a, w c, w b, w d⟩
  change grskTranspose (Function.update (Function.update w a (grskSquareMove X).nw) d (grskSquareMove X).se) =
    Function.update (Function.update (grskTranspose w) a.swap (grskSquareMove
      ⟨(grskTranspose w) a.swap, (grskTranspose w) c.swap, (grskTranspose w) b.swap, (grskTranspose w) d.swap⟩).nw)
      d.swap (grskSquareMove
        ⟨(grskTranspose w) a.swap, (grskTranspose w) c.swap, (grskTranspose w) b.swap, (grskTranspose w) d.swap⟩).se
  rw [grskTranspose_update, grskTranspose_update]
  simp only [grskTranspose, Prod.swap_swap]
  change Function.update (Function.update (grskTranspose w) a.swap (grskSquareMove X).nw) d.swap
      (grskSquareMove X).se =
    Function.update (Function.update (grskTranspose w) a.swap (grskSquareMove Y).nw) d.swap
      (grskSquareMove Y).se
  have hn : (grskSquareMove X).nw = (grskSquareMove Y).nw := by
    apply Subtype.ext
    simp only [grskSquareMove_nw, X, Y, mul_comm (w b).val (w c).val, add_comm (w b).val (w c).val]
  have hs : (grskSquareMove X).se = (grskSquareMove Y).se := by
    apply Subtype.ext
    simp only [grskSquareMove_se, X, Y, add_comm (w b).val (w c).val]
  rw [hn, hs]

/-- Transposition carries a local move to the local move at the transposed cell. -/
theorem grskTranspose_localMove {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    grskTranspose (grskLocalMove i j w) = grskLocalMove j i (grskTranspose w) := by
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · simp [grskLocalMove, hi, hj]
    · simp only [grskLocalMove, hi, hj, dite_eq_left]
      exact grskTranspose_boundaryArrayMove w (p := (i, previousIndex j)) (q := (i, j))
        (fun h ↦ previousIndex_ne hj (congrArg Prod.snd h))
        (fun h ↦ previousIndex_ne hj (congrArg Prod.fst h))
  · by_cases hj : j.val = 0
    · simp only [grskLocalMove, hi, hj, dite_eq_left]
      exact grskTranspose_boundaryArrayMove w (p := (previousIndex i, j)) (q := (i, j))
        (fun h ↦ previousIndex_ne hi (congrArg Prod.fst h))
        (fun h ↦ previousIndex_ne hi (congrArg Prod.snd h))
    · simp only [grskLocalMove, hi, hj]
      exact grskTranspose_squareArrayMove w (a := (previousIndex i, previousIndex j))
        (b := (previousIndex i, j)) (c := (i, previousIndex j)) (d := (i, j))
        (fun h ↦ previousIndex_ne hj (congrArg Prod.snd h).symm)
        (fun h ↦ previousIndex_ne hi (congrArg Prod.fst h))
        (fun h ↦ previousIndex_ne hi (congrArg Prod.fst h).symm)
        (fun h ↦ previousIndex_ne hj (congrArg Prod.snd h))
        (fun h ↦ previousIndex_ne hi (congrArg Prod.fst h))
        (fun h ↦ previousIndex_ne hi (congrArg Prod.snd h).symm)
        (fun h ↦ previousIndex_ne hj (congrArg Prod.fst h))
        (fun h ↦ previousIndex_ne hj (congrArg Prod.fst h).symm)
        (fun h ↦ previousIndex_ne hi (congrArg Prod.snd h))
        (fun h ↦ previousIndex_ne hj (congrArg Prod.fst h))


/-- Transposition commutes with a full diagonal insertion. -/
theorem grskTranspose_insert {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    grskTranspose (grskInsert i j w) = grskInsert j i (grskTranspose w) := by
  unfold grskInsert
  rw [min_comm j.val i.val]
  generalize List.range (min i.val j.val + 1) = L
  have h (T : GRSKRectangle m n ≃ GRSKRectangle m n) (U : GRSKRectangle n m ≃ GRSKRectangle n m)
      (hTU : grskTranspose (T w) = U (grskTranspose w)) :
      grskTranspose ((L.foldl (fun A k ↦ A.trans (grskLocalMove
        ⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩ ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩)) T) w) =
      (L.foldl (fun A k ↦ A.trans (grskLocalMove
        ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩ ⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩)) U)
        (grskTranspose w) := by
    induction L generalizing T U with
    | nil => exact hTU
    | cons k L ih =>
      apply ih
      rw [Equiv.trans_apply, Equiv.trans_apply, grskTranspose_localMove, hTU]
  exact h _ _ rfl

/-- The diagonal on which a rectangular insertion changes entries. -/
@[expose] def grskDiagonal {m n : ℕ} (p : Fin m × Fin n) : ℤ := (p.1.val : ℤ) - p.2.val

theorem previousIndex_val_int {n : ℕ} {j : Fin n} (hj : j.val ≠ 0) :
    ((previousIndex j).val : ℤ) = (j.val : ℤ) - 1 := by
  change ((j.val - 1 : ℕ) : ℤ) = _
  exact Int.ofNat_sub (by omega)

/-- A local move leaves every other diagonal unchanged. -/
theorem grskLocalMove_off_diagonal {m n : ℕ} (i : Fin m) (j : Fin n) (w : GRSKRectangle m n)
    (p : Fin m × Fin n) (h : grskDiagonal p ≠ grskDiagonal (i, j)) :
    grskLocalMove i j w p = w p := by
  have h₀ : p ≠ (i, j) := fun h' ↦ h (congrArg grskDiagonal h')
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [grskLocalMove, hi, hj]
  · simp only [grskLocalMove, hi, hj, dite_eq_left]
    change Function.update w (i, j) _ p = _
    exact Function.update_of_ne h₀ _ _
  · simp only [grskLocalMove, hi, hj, dite_eq_left]
    change Function.update w (i, j) _ p = _
    exact Function.update_of_ne h₀ _ _
  · simp only [grskLocalMove, hi, hj]
    change Function.update (Function.update w (previousIndex i, previousIndex j) _) (i, j) _ p = _
    rw [Function.update_of_ne h₀, Function.update_of_ne]
    intro he
    apply h
    rw [he]
    simp only [grskDiagonal, previousIndex_val_int hi, previousIndex_val_int hj]
    omega

theorem grskLocalMove_agree {m n : ℕ} (i : Fin m) (j : Fin n)
    {x y : GRSKRectangle m n}
    (h : ∀ p, grskDiagonal (i, j) - 1 ≤ grskDiagonal p → grskDiagonal p ≤ grskDiagonal (i, j) + 1 →
      x p = y p) (p : Fin m × Fin n) (hp : grskDiagonal p = grskDiagonal (i, j)) :
    grskLocalMove i j x p = grskLocalMove i j y p := by
  have heq : x (i, j) = y (i, j) := h _ (by omega) (by omega)
  have hp' : x p = y p := h _ (by omega) (by omega)
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [grskLocalMove, hi, hj, hp']
  · simp only [grskLocalMove, hi, hj, dite_eq_left]
    have hpred : grskDiagonal (i, previousIndex j) = grskDiagonal (i, j) + 1 := by
      simp only [grskDiagonal, previousIndex_val_int hj]
      omega
    have he := h (i, previousIndex j) (by omega) (by omega)
    change Function.update x (i, j) (grskBoundaryMove (x (i, previousIndex j)) (x (i, j))) p =
      Function.update y (i, j) (grskBoundaryMove (y (i, previousIndex j)) (y (i, j))) p
    rw [he, heq]
    by_cases hz : p = (i, j)
    · simp [hz]
    · simp [Function.update_of_ne hz, hp']
  · simp only [grskLocalMove, hi, hj, dite_eq_left]
    have hpred : grskDiagonal (previousIndex i, j) = grskDiagonal (i, j) - 1 := by
      simp only [grskDiagonal, previousIndex_val_int hi]
      omega
    have he := h (previousIndex i, j) (by omega) (by omega)
    change Function.update x (i, j) (grskBoundaryMove (x (previousIndex i, j)) (x (i, j))) p =
      Function.update y (i, j) (grskBoundaryMove (y (previousIndex i, j)) (y (i, j))) p
    rw [he, heq]
    by_cases hz : p = (i, j)
    · simp [hz]
    · simp [Function.update_of_ne hz, hp']
  · simp only [grskLocalMove, hi, hj]
    let a := (previousIndex i, previousIndex j)
    let b := (previousIndex i, j)
    let c := (i, previousIndex j)
    let d := (i, j)
    let X : GRSKSquare := ⟨x a, x b, x c, x d⟩
    let Y : GRSKSquare := ⟨y a, y b, y c, y d⟩
    have ha : grskDiagonal a = grskDiagonal d := by
      simp only [a, d, grskDiagonal, previousIndex_val_int hi, previousIndex_val_int hj]
      omega
    have hb : grskDiagonal b = grskDiagonal d - 1 := by
      simp only [b, d, grskDiagonal, previousIndex_val_int hi]
      omega
    have hc : grskDiagonal c = grskDiagonal d + 1 := by
      simp only [c, d, grskDiagonal, previousIndex_val_int hj]
      omega
    change grskDiagonal a = grskDiagonal (i, j) at ha
    change grskDiagonal b = grskDiagonal (i, j) - 1 at hb
    change grskDiagonal c = grskDiagonal (i, j) + 1 at hc
    have hXY : X = Y :=
      GRSKSquare.ext (h a (by omega) (by omega)) (h b (by omega) (by omega))
        (h c (by omega) (by omega)) heq
    change Function.update (Function.update x a (grskSquareMove X).nw) d (grskSquareMove X).se p =
      Function.update (Function.update y a (grskSquareMove Y).nw) d (grskSquareMove Y).se p
    rw [hXY]
    by_cases hs : p = d
    · simp [hs]
    · by_cases hw : p = a
      · rw [Function.update_of_ne hs, Function.update_of_ne hs, hw, Function.update_self,
          Function.update_self]
      · simp [Function.update_of_ne hs, Function.update_of_ne hw, hp']

private theorem grskInsert_fold_off_diagonal {m n : ℕ} (i : Fin m) (j : Fin n)
    (L : List ℕ) (hL : ∀ k ∈ L, k ≤ min i.val j.val)
    (T : GRSKRectangle m n ≃ GRSKRectangle m n)
    (w : GRSKRectangle m n) (p : Fin m × Fin n) (hp : grskDiagonal p ≠ grskDiagonal (i, j)) :
    (L.foldl (fun A k ↦ A.trans (grskLocalMove
      ⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩
      ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩)) T) w p = T w p := by
  induction L generalizing T with
  | nil => rfl
  | cons k L ih =>
    rw [List.foldl_cons, ih (fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)), Equiv.trans_apply]
    apply grskLocalMove_off_diagonal
    have hk := hL k (List.mem_cons_self ..)
    rw [le_min_iff] at hk
    simp only [grskDiagonal, Int.ofNat_sub hk.1, Int.ofNat_sub hk.2] at hp ⊢
    omega

theorem grskInsert_off_diagonal {m n : ℕ} (i : Fin m) (j : Fin n) (w : GRSKRectangle m n)
    (p : Fin m × Fin n) (hp : grskDiagonal p ≠ grskDiagonal (i, j)) :
    grskInsert i j w p = w p :=
  grskInsert_fold_off_diagonal i j _ (fun _ hk ↦ Nat.lt_succ_iff.mp (List.mem_range.mp hk)) _ w p hp

theorem grskInsert_agree {m n : ℕ} (i : Fin m) (j : Fin n) {x y : GRSKRectangle m n}
    (h : ∀ p, grskDiagonal (i, j) - 1 ≤ grskDiagonal p → grskDiagonal p ≤ grskDiagonal (i, j) + 1 →
      x p = y p) (p : Fin m × Fin n) (hp : grskDiagonal p = grskDiagonal (i, j)) :
    grskInsert i j x p = grskInsert i j y p := by
  unfold grskInsert
  generalize hL : List.range (min i.val j.val + 1) = L
  have hL' (k : ℕ) (hk : k ∈ L) : k ≤ min i.val j.val := by
    rw [← hL] at hk
    exact Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  clear hL
  have hall (A : GRSKRectangle m n ≃ GRSKRectangle m n)
      (hA : ∀ q, grskDiagonal (i, j) - 1 ≤ grskDiagonal q → grskDiagonal q ≤ grskDiagonal (i, j) + 1 →
        A x q = A y q) :
      (L.foldl (fun B k ↦ B.trans (grskLocalMove
        ⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩
        ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩)) A) x p =
      (L.foldl (fun B k ↦ B.trans (grskLocalMove
        ⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩
        ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩)) A) y p := by
    induction L generalizing A with
    | nil => exact hA p (by omega) (by omega)
    | cons k L ih =>
      simp only [List.foldl_cons]
      apply ih (fun k hk ↦ hL' k (List.mem_cons_of_mem _ hk))
      intro q hq₁ hq₂
      rw [Equiv.trans_apply, Equiv.trans_apply]
      let i' : Fin m := ⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩
      let j' : Fin n := ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩
      change grskLocalMove i' j' (A x) q = grskLocalMove i' j' (A y) q
      have hk := hL' k (List.mem_cons_self ..)
      rw [le_min_iff] at hk
      have hd : grskDiagonal (i', j') = grskDiagonal (i, j) := by
        simp only [grskDiagonal, i', j', Int.ofNat_sub hk.1, Int.ofNat_sub hk.2]
        omega
      by_cases he : grskDiagonal q = grskDiagonal (i, j)
      · exact grskLocalMove_agree i' j' (by simpa only [hd] using hA) q (he.trans hd.symm)
      · simp only [grskLocalMove_off_diagonal i' j' _ q (fun h ↦ he (h.trans hd))]
        exact hA q hq₁ hq₂
  exact hall _ h

/-- Insertions whose diagonals differ by at least two commute. In particular,
this applies to incomparable cells in the row and column order. -/
theorem grskInsert_commute {m n : ℕ} (p q : Fin m × Fin n)
    (h : grskDiagonal p + 1 < grskDiagonal q ∨ grskDiagonal q + 1 < grskDiagonal p) :
    Function.Commute (grskInsert p.1 p.2) (grskInsert q.1 q.2) := by
  intro w
  funext z
  by_cases hp : grskDiagonal z = grskDiagonal p
  · have hq : grskDiagonal z ≠ grskDiagonal q := by rcases h with h | h <;> omega
    rw [grskInsert_off_diagonal q.1 q.2 _ z hq]
    apply grskInsert_agree p.1 p.2 _ z hp
    intro u h₁ h₂
    change grskDiagonal p - 1 ≤ grskDiagonal u at h₁
    change grskDiagonal u ≤ grskDiagonal p + 1 at h₂
    refine grskInsert_off_diagonal q.1 q.2 w u ?_
    change grskDiagonal u ≠ grskDiagonal q
    rcases h with h | h <;> omega
  · rw [grskInsert_off_diagonal p.1 p.2 _ z hp]
    by_cases hq : grskDiagonal z = grskDiagonal q
    · symm
      apply grskInsert_agree q.1 q.2 _ z hq
      intro u h₁ h₂
      change grskDiagonal q - 1 ≤ grskDiagonal u at h₁
      change grskDiagonal u ≤ grskDiagonal q + 1 at h₂
      refine grskInsert_off_diagonal p.1 p.2 w u ?_
      change grskDiagonal u ≠ grskDiagonal p
      rcases h with h | h <;> omega
    · rw [grskInsert_off_diagonal q.1 q.2 _ z hq, grskInsert_off_diagonal q.1 q.2 _ z hq,
        grskInsert_off_diagonal p.1 p.2 _ z hp]

private theorem commute_foldl {A I : Type*} (f : A → A) (g : I → A → A) (L : List I)
    (h : ∀ i ∈ L, Function.Commute f (g i)) (x : A) :
    f (L.foldl (fun a i ↦ g i a) x) = L.foldl (fun a i ↦ g i a) (f x) := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)), h i (List.mem_cons_self ..)]

private theorem sweep_eq_of_linearExtensions {A I : Type*} [LE I] (f : I → A → A)
    (L M : List I) (hLM : L.Perm M)
    (hL : L.Pairwise (fun i j ↦ ¬ j ≤ i)) (hM : M.Pairwise (fun i j ↦ ¬ j ≤ i))
    (hcomm : ∀ i j, ¬ i ≤ j → ¬ j ≤ i → Function.Commute (f i) (f j)) (w : A) :
    L.foldl (fun a i ↦ f i a) w = M.foldl (fun a i ↦ f i a) w := by
  induction L generalizing M w with
  | nil => cases hLM.nil_eq; rfl
  | cons i L ih =>
    have hiM : i ∈ M := hLM.subset (List.mem_cons_self ..)
    obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hiM
    obtain ⟨hLbefore, hLtail⟩ := List.pairwise_cons.mp hL
    have hMtail : (M₁ ++ M₂).Pairwise (fun i j ↦ ¬ j ≤ i) :=
      hM.sublist ((List.sublist_cons_self ..).append_left M₁)
    have hperm : L.Perm (M₁ ++ M₂) := (hLM.trans List.perm_middle).cons_inv
    have hind : ∀ j ∈ M₁, Function.Commute (f i) (f j) := by
      intro j hj
      have hji := (List.pairwise_append.mp hM).2.2 j hj i (List.mem_cons_self ..)
      have hjL : j ∈ L := hperm.symm.subset (List.mem_append_left _ hj)
      exact hcomm _ _ hji (hLbefore _ hjL)
    simp only [List.foldl_cons, List.foldl_append]
    rw [commute_foldl (f i) f M₁ hind]
    exact (ih _ hperm hLtail hMtail (f i w)).trans (List.foldl_append ..)

private theorem grskInsert_commute_incomparable {m n : ℕ} (p q : Fin m × Fin n)
    (hp : ¬ p ≤ q) (hq : ¬ q ≤ p) :
    Function.Commute (grskInsert p.1 p.2) (grskInsert q.1 q.2) := by
  change ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) at hp
  change ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) at hq
  apply grskInsert_commute p q
  simp only [grskDiagonal]
  omega

/-- Changing a rectangular insertion order by reordering incomparable cells
does not affect the resulting array. -/
theorem grskSweep_eq_of_linearExtensions {m n : ℕ}
    (L M : List (Fin m × Fin n)) (hLM : L.Perm M)
    (hL : L.Pairwise (fun i j ↦ ¬ j ≤ i)) (hM : M.Pairwise (fun i j ↦ ¬ j ≤ i))
    (w : GRSKRectangle m n) :
    L.foldl (fun a p ↦ grskInsert p.1 p.2 a) w =
      M.foldl (fun a p ↦ grskInsert p.1 p.2 a) w :=
  sweep_eq_of_linearExtensions (fun p ↦ grskInsert p.1 p.2) L M hLM hL hM
    grskInsert_commute_incomparable w

private theorem firstRow_before_columns {A I J : Type*} [LT J] (step : I → J → A → A)
    (r : I) (R : List I) (C : List J)
    (hC : C.Pairwise (· < ·))
    (h : ∀ i ∈ R, ∀ j k, j < k → Function.Commute (step r k) (step i j)) (x : A) :
    C.foldl (fun a j ↦ (r :: R).foldl (fun b i ↦ step i j b) a) x =
      C.foldl (fun a j ↦ R.foldl (fun b i ↦ step i j b) a)
        (C.foldl (fun a j ↦ step r j a) x) := by
  induction C generalizing x with
  | nil => rfl
  | cons j C ih =>
    obtain ⟨hj, htail⟩ := List.pairwise_cons.mp hC
    simp only [List.foldl_cons]
    simp only [List.foldl_cons] at ih
    rw [ih htail]
    have hcomm (i : I) (hi : i ∈ R) : Function.Commute
        (fun a ↦ C.foldl (fun a k ↦ step r k a) a) (step i j) := by
      intro a
      exact (commute_foldl (step i j) (step r) C (fun k hk ↦ (h i hi j k (hj k hk)).symm) a).symm
    rw [commute_foldl (fun a ↦ C.foldl (fun a k ↦ step r k a) a) (fun i ↦ step i j) R hcomm]

/-- For commuting incomparable updates, either lexicographic order gives
the same grid transform. -/
private theorem gridFold_swap {A I J : Type*} [LT I] [LT J] (step : I → J → A → A)
    (R : List I) (C : List J) (hR : R.Pairwise (· < ·)) (hC : C.Pairwise (· < ·))
    (h : ∀ i i' j j', i < i' → j < j' → Function.Commute (step i j') (step i' j)) (x : A) :
    R.foldl (fun a i ↦ C.foldl (fun b j ↦ step i j b) a) x =
      C.foldl (fun a j ↦ R.foldl (fun b i ↦ step i j b) a) x := by
  induction R generalizing x with
  | nil => simp
  | cons i R ih =>
    obtain ⟨hi,hR'⟩ := List.pairwise_cons.mp hR
    rw [List.foldl_cons, ih hR', firstRow_before_columns step i R C hC
      (fun i' hi' j j' hj ↦ h i i' j j' (hi _ hi') hj)]

private theorem equiv_foldl_apply {I A : Type*} (L : List I) (g : I → A ≃ A)
    (T : A ≃ A) (x : A) :
    (L.foldl (fun A i ↦ A.trans (g i)) T) x = L.foldl (fun a i ↦ g i a) (T x) := by
  induction L generalizing T with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons, ih, Equiv.trans_apply]

theorem geometricRSKRectangle_apply (m n : ℕ) (w : GRSKRectangle m n) :
    geometricRSKRectangle m n w = (List.finRange m).foldl
      (fun a i ↦ (List.finRange n).foldl (fun b j ↦ grskInsert i j b) a) w := by
  unfold geometricRSKRectangle
  suffices ∀ (R : List (Fin m)) (T : GRSKRectangle m n ≃ GRSKRectangle m n),
      (R.foldl (fun A i ↦ (List.finRange n).foldl (fun B j ↦ B.trans (grskInsert i j)) A) T) w =
        R.foldl (fun a i ↦ (List.finRange n).foldl (fun b j ↦ grskInsert i j b) a) (T w) from
    this _ _
  intro R
  induction R with
  | nil => intro T; rfl
  | cons i R ih =>
    intro T
    simp only [List.foldl_cons, ih, equiv_foldl_apply]

private theorem grskTranspose_gridFold {m n : ℕ} (R : List (Fin m)) (C : List (Fin n))
    (w : GRSKRectangle m n) :
    grskTranspose (R.foldl (fun a i ↦ C.foldl (fun b j ↦ grskInsert i j b) a) w) =
      R.foldl (fun a i ↦ C.foldl (fun b j ↦ grskInsert j i b) a) (grskTranspose w) := by
  induction R generalizing w with
  | nil => rfl
  | cons i R ih =>
    simp only [List.foldl_cons, ih]
    congr 1
    clear ih
    induction C generalizing w with
    | nil => rfl
    | cons j C ih =>
      simp only [List.foldl_cons, ih, grskTranspose_insert]

/-- The full rectangular correspondence commutes with transposition. -/
theorem geometricRSKRectangle_transpose {m n : ℕ} (w : GRSKRectangle m n) :
    grskTranspose (geometricRSKRectangle m n w) = geometricRSKRectangle n m (grskTranspose w) := by
  rw [geometricRSKRectangle_apply, geometricRSKRectangle_apply, grskTranspose_gridFold]
  have hr (k : ℕ) : (List.finRange k).Pairwise (· < ·) := by
    rw [List.finRange, List.pairwise_ofFn]
    exact fun _ _ h ↦ h
  exact gridFold_swap (fun i j ↦ grskInsert j i) _ _ (hr m) (hr n)
    (fun i i' j j' hi hj ↦ grskInsert_commute (j', i) (j, i') (Or.inr (by
      simp only [grskDiagonal]
      have hi' : (i.val : ℤ) < i'.val := by exact_mod_cast hi
      have hj' : (j.val : ℤ) < j'.val := by exact_mod_cast hj
      omega))) _

/-- The rectangular correspondence restricts to a bijection on positive
symmetric squares. -/
@[expose] noncomputable def geometricRSKSymmetric (n : ℕ) :
    {w : GRSKRectangle n n // grskTranspose w = w} ≃
      {w : GRSKRectangle n n // grskTranspose w = w} :=
  (geometricRSKRectangle n n).subtypeEquiv fun w ↦ by
    rw [geometricRSKRectangle_transpose, EmbeddingLike.apply_eq_iff_eq]

private theorem measurePreserving_update_one {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    (g : ({j : I // j ≠ i} → ℝ) → ℝ → ℝ) (hmeas : Measurable (Function.uncurry g))
    (hg : ∀ x, MeasurePreserving (g x) volume volume) :
    MeasurePreserving (fun x : I → ℝ ↦ Function.update x i (g (fun j ↦ x j.val) (x i))) volume volume := by
  let R := {j : I // j ≠ i}
  let Q := {j : I // ¬ j ≠ i}
  let _ : Unique Q := ⟨⟨⟨i, not_not_intro rfl⟩⟩, fun j ↦ Subtype.ext (not_not.mp j.property)⟩
  let e₀ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) (fun j ↦ j ≠ i)
  let e₁ := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (R → ℝ)) (MeasurableEquiv.funUnique Q ℝ)
  let e := e₀.trans e₁
  have h₀ : MeasurePreserving e₀ volume volume := volume_preserving_piEquivPiSubtypeProd _ _
  have h₁ : MeasurePreserving e₁ volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    convert (MeasurePreserving.id (volume : Measure (R → ℝ))).prod
      (volume_preserving_funUnique Q ℝ) using 2
    congr 2
    simp only [volume_pi]
    congr 1
    exact Subsingleton.elim _ _
  have he : MeasurePreserving e volume volume := h₁.comp h₀
  have heval (x : I → ℝ) : e x = ((fun j : R ↦ x j.val), x i) := rfl
  let G (x : (R → ℝ) × ℝ) := (x.1, g x.1 x.2)
  have hG : MeasurePreserving G volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure (R → ℝ))).skew_product hmeas
      (Eventually.of_forall fun x ↦ (hg x).map_eq)
  have hC := (he.symm e).comp (hG.comp he)
  convert hC using 1
  funext x
  apply e.injective
  rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.apply_symm_apply, heval, heval]
  congr 1
  · funext j
    exact Function.update_of_ne j.property _ _
  · exact Function.update_self _ _ _

@[expose] noncomputable def logArray {I : Type*} (w : I → PositiveWeight) : I → ℝ :=
  fun i ↦ log (w i).val

@[expose] noncomputable def expArray {I : Type*} (x : I → ℝ) : I → PositiveWeight :=
  fun i ↦ ⟨exp (x i), exp_pos _⟩

@[expose] noncomputable def grskLogged {I : Type*} (A : (I → PositiveWeight) ≃ (I → PositiveWeight)) :
    (I → ℝ) → (I → ℝ) := fun x ↦ logArray (A (expArray x))

private theorem grskLogged_refl {I : Type*} :
    grskLogged (Equiv.refl (I → PositiveWeight)) = id := by
  funext x i
  exact log_exp _

private theorem grskLogged_trans {I : Type*} (A B : (I → PositiveWeight) ≃ (I → PositiveWeight)) :
    grskLogged (A.trans B) = grskLogged B ∘ grskLogged A := by
  funext x
  change logArray (B (A (expArray x))) =
    logArray (B (expArray (logArray (A (expArray x)))))
  have he (w : I → PositiveWeight) : expArray (logArray w) = w := by
    funext i
    exact Subtype.ext (exp_log (w i).property)
  rw [he]

private theorem logArray_update {I : Type*} [DecidableEq I] (w : I → PositiveWeight) (i : I)
    (u : PositiveWeight) :
    logArray (Function.update w i u) = Function.update (logArray w) i (log u.val) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [logArray]
  · simp [logArray, h]

theorem measurePreserving_grskLogged_boundaryArrayMove {I : Type*} [Fintype I] [DecidableEq I]
    (prev cell : I) (h : prev ≠ cell) :
    MeasurePreserving (grskLogged (boundaryArrayMove prev cell h)) volume volume := by
  let g (x : ({i : I // i ≠ cell} → ℝ)) (t : ℝ) := t + x ⟨prev, h⟩
  have hg : Measurable (Function.uncurry g) := by
    unfold g Function.uncurry
    fun_prop
  have he (x : I → ℝ) : grskLogged (boundaryArrayMove prev cell h) x =
      Function.update x cell (g (fun j ↦ x j.val) (x cell)) := by
    change logArray (Function.update (expArray x) cell
      (grskBoundaryMove (expArray x prev) (expArray x cell))) = _
    rw [logArray_update, grskBoundaryMove_log]
    rw [show logArray (expArray x) = x from funext fun i ↦ log_exp (x i)]
    simp only [expArray, log_exp, g]
  rw [show grskLogged (boundaryArrayMove prev cell h) = _ from funext he]
  exact measurePreserving_update_one cell g hg fun x ↦ measurePreserving_add_right volume (x ⟨prev, h⟩)

theorem measurePreserving_grskLogged_squareArrayMove {I : Type*} [Fintype I] [DecidableEq I]
    (nw ne sw se : I) (hne : ne ≠ nw) (hne' : ne ≠ se) (hsw : sw ≠ nw) (hsw' : sw ≠ se)
    (hdiag : nw ≠ se) :
    MeasurePreserving (grskLogged (squareArrayMove nw ne sw se hne hne' hsw hsw' hdiag)) volume volume := by
  let g (x : ({i : I // i ≠ nw} → ℝ)) (t : ℝ) :=
    x ⟨ne, hne⟩ + x ⟨sw, hsw⟩ - log (exp (x ⟨ne, hne⟩) + exp (x ⟨sw, hsw⟩)) - t
  let h (x : ({i : I // i ≠ se} → ℝ)) (t : ℝ) :=
    t + log (exp (x ⟨ne, hne'⟩) + exp (x ⟨sw, hsw'⟩))
  have h₁ : MeasurePreserving (fun x : I → ℝ ↦ Function.update x nw (g (fun j ↦ x j.val) (x nw))) volume volume := by
    apply measurePreserving_update_one nw g
    · unfold g Function.uncurry
      fun_prop
    · intro x
      simpa only [g, Function.comp_def, sub_eq_add_neg] using
        (measurePreserving_add_left volume
          (x ⟨ne, hne⟩ + x ⟨sw, hsw⟩ - log (exp (x ⟨ne, hne⟩) + exp (x ⟨sw, hsw⟩)))).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
  have h₂ : MeasurePreserving (fun x : I → ℝ ↦ Function.update x se (h (fun j ↦ x j.val) (x se))) volume volume := by
    apply measurePreserving_update_one se h
    · unfold h Function.uncurry
      fun_prop
    · intro x
      exact measurePreserving_add_right volume (log (exp (x ⟨ne, hne'⟩) + exp (x ⟨sw, hsw'⟩)))
  convert h₂.comp h₁ using 1
  funext x
  let w := expArray x
  let u : GRSKSquare := ⟨w nw, w ne, w sw, w se⟩
  let v := grskSquareMove u
  have hn : log v.nw.val = g (fun j ↦ x j.val) (x nw) := by
    have he := congrArg (fun t : (ℝ × ℝ) × (ℝ × ℝ) ↦ t.2.1) (grskSquareLogs_move u)
    simpa only [grskSquareLogs, grskLogSquareMove, u, w, v, expArray, log_exp, g] using he
  have hs : log v.se.val = h (fun j ↦ x j.val) (x se) := by
    have he := congrArg (fun t : (ℝ × ℝ) × (ℝ × ℝ) ↦ t.2.2) (grskSquareLogs_move u)
    simpa only [grskSquareLogs, grskLogSquareMove, u, w, v, expArray, log_exp, h] using he
  change logArray (Function.update (Function.update w nw v.nw) se v.se) = _
  rw [logArray_update, logArray_update, hn, hs, Function.comp_apply]
  have hw : logArray w = x := funext fun _ ↦ log_exp _
  rw [hw]
  simp only [h, Function.update_of_ne hne, Function.update_of_ne hsw, Function.update_of_ne hdiag.symm]

private theorem measurePreserving_grskLogged_localMove {m n : ℕ} (i : Fin m) (j : Fin n) :
    MeasurePreserving (grskLogged (grskLocalMove i j)) volume volume := by
  unfold grskLocalMove
  split
  · split
    · rw [grskLogged_refl]
      exact MeasurePreserving.id _
    · exact measurePreserving_grskLogged_boundaryArrayMove _ _ _
  · split
    · exact measurePreserving_grskLogged_boundaryArrayMove _ _ _
    · exact measurePreserving_grskLogged_squareArrayMove _ _ _ _ _ _ _ _ _

private theorem measurePreserving_grskLogged_insert {m n : ℕ} (i : Fin m) (j : Fin n) :
    MeasurePreserving (grskLogged (grskInsert i j)) volume volume := by
  unfold grskInsert
  generalize List.range (min i.val j.val + 1) = L
  have hall (A : GRSKRectangle m n ≃ GRSKRectangle m n)
      (hA : MeasurePreserving (grskLogged A) volume volume) :
      MeasurePreserving (grskLogged (L.foldl (fun B k ↦ B.trans (grskLocalMove
        ⟨i.val - k, (Nat.sub_le ..).trans_lt i.isLt⟩
        ⟨j.val - k, (Nat.sub_le ..).trans_lt j.isLt⟩)) A)) volume volume := by
    induction L generalizing A with
    | nil => exact hA
    | cons k L ih =>
      apply ih
      rw [grskLogged_trans]
      exact (measurePreserving_grskLogged_localMove _ _).comp hA
  exact hall _ (by rw [grskLogged_refl]; exact MeasurePreserving.id _)

/-- Geometric RSK on the full rectangle preserves Lebesgue measure in the
logarithms of the entries. -/
theorem measurePreserving_log_geometricRSKRectangle (m n : ℕ) :
    MeasurePreserving (fun x : (Fin m × Fin n) → ℝ ↦
      fun i ↦ log ((geometricRSKRectangle m n (fun j ↦ ⟨exp (x j), exp_pos _⟩)) i).val)
      volume volume := by
  change MeasurePreserving (grskLogged (geometricRSKRectangle m n)) volume volume
  unfold geometricRSKRectangle
  have hrow (i : Fin m) (L : List (Fin n)) (T : GRSKRectangle m n ≃ GRSKRectangle m n)
      (hT : MeasurePreserving (grskLogged T) volume volume) :
      MeasurePreserving (grskLogged (L.foldl (fun U j ↦ U.trans (grskInsert i j)) T)) volume volume := by
    induction L generalizing T with
    | nil => exact hT
    | cons j L ih =>
      apply ih
      rw [grskLogged_trans]
      exact (measurePreserving_grskLogged_insert i j).comp hT
  generalize List.finRange m = L
  have hall (T : GRSKRectangle m n ≃ GRSKRectangle m n)
      (hT : MeasurePreserving (grskLogged T) volume volume) :
      MeasurePreserving (grskLogged (L.foldl
        (fun A i ↦ (List.finRange n).foldl (fun U j ↦ U.trans (grskInsert i j)) A) T)) volume volume := by
    induction L generalizing T with
    | nil => exact hT
    | cons i L ih => exact ih _ (hrow i _ T hT)
  exact hall _ (by rw [grskLogged_refl]; exact MeasurePreserving.id _)

end HalfSpaceKPZ.Polymer
