module

public import HalfSpaceKPZ.Polymer.TropicalIntegralDysonChart

/-! # Coordinates for the hidden entries of any finite tropical triangle -/

noncomputable section
public section

namespace HalfSpaceKPZ.Polymer

/-- Indices of the coordinates below a row of width n. -/
@[expose] def TropicalHiddenIndex : ℕ → Type
  | 0 => Empty
  | n+1 => TropicalHiddenIndex n ⊕ Fin n

instance (n : ℕ) : Fintype (TropicalHiddenIndex n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih => exact inferInstanceAs (Fintype (TropicalHiddenIndex n ⊕ Fin n))

/-- Interlacing in a common ordered coordinate system. -/
@[expose] def tropicalHiddenInterlaces {R : Type*} [LE R] :
    (n : ℕ) → (Fin n → R) → (TropicalHiddenIndex n → R) → Prop
  | 0, _, _ => True
  | n+1, x, y =>
      (∀ i : Fin n, x i.succ ≤ y (.inr i) ∧ y (.inr i) ≤ x i.castSucc) ∧
      tropicalHiddenInterlaces n (fun i ↦ y (.inr i)) (fun i ↦ y (.inl i))

namespace IntegralTropicalTriangle

/-- Read the finite lower rows of an integral triangle. -/
@[expose] def hiddenCoordinates : {n : ℕ} → IntegralTropicalTriangle n → TropicalHiddenIndex n → ℤ
  | 0, .empty => fun i ↦ nomatch i
  | n+1, .addRow l _ => Sum.elim (hiddenCoordinates l) (fun i : Fin n ↦ l.upper i)

/-- Reassemble the padded integral rows from the finite hidden coordinates
and the prescribed descending top row. -/
@[expose] def ofHiddenCoordinates : (n : ℕ) → (Fin n → ℤ) →
    (TropicalHiddenIndex n → ℤ) → IntegralTropicalTriangle n
  | 0, _, _ => .empty
  | n+1, x, y =>
      (ofHiddenCoordinates n (fun i ↦ y (.inr i)) (fun i ↦ y (.inl i))).addRow
        (fun j ↦ if hj : j < n+1 then x ⟨j,hj⟩ else 0)

theorem upper_ofHiddenCoordinates {n : ℕ} (x : Fin n → ℤ)
    (y : TropicalHiddenIndex n → ℤ) (i : Fin n) :
    (ofHiddenCoordinates n x y).upper i = x i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    change (if hj : i.val < n+1 then x ⟨i.val,hj⟩ else 0) = x i
    exact dite_eq_left i.isLt

theorem hiddenCoordinates_ofHiddenCoordinates {n : ℕ} (x : Fin n → ℤ)
    (y : TropicalHiddenIndex n → ℤ) :
    (ofHiddenCoordinates n x y).hiddenCoordinates = y := by
  induction n with
  | zero => funext i; exact nomatch i
  | succ n ih =>
    funext i
    change Sum.elim _ _ i = y i
    cases i with
    | inl i =>
      change (ofHiddenCoordinates n _ _).hiddenCoordinates i = _
      rw [ih]
    | inr i =>
      change (ofHiddenCoordinates n _ _).upper i = _
      rw [upper_ofHiddenCoordinates]

theorem padded_ofHiddenCoordinates {n : ℕ} (x : Fin n → ℤ)
    (y : TropicalHiddenIndex n → ℤ) :
    (ofHiddenCoordinates n x y).Padded := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih _ _,fun j hj ↦ ?_⟩
    simp only [dite_eq_right (not_lt.mpr hj)]

theorem ofHiddenCoordinates_eq {n : ℕ} {t : IntegralTropicalTriangle n} (ht : t.Padded) :
    ofHiddenCoordinates n (fun i ↦ t.upper i) t.hiddenCoordinates = t := by
  induction t with
  | empty => rfl
  | @addRow n l row ih =>
    change (ofHiddenCoordinates n (fun i ↦ l.upper i) l.hiddenCoordinates).addRow _ = l.addRow row
    rw [ih ht.1]
    congr 1
    funext j
    by_cases hj : j < n+1
    · simp [hj]
    · simpa only [dite_eq_right hj] using (ht.2 j (not_lt.mp hj)).symm

theorem interlaces_iff_hiddenCoordinates {n : ℕ} (t : IntegralTropicalTriangle n) :
    t.Interlaces ↔ tropicalHiddenInterlaces n (fun i ↦ t.upper i) t.hiddenCoordinates := by
  induction t with
  | empty => rfl
  | @addRow n l row ih =>
    change (l.Interlaces ∧ integralAdjacentInterlaces n row l.upper) ↔
      ((∀ i : Fin n, row (i.val+1) ≤ l.upper i.val ∧ l.upper i.val ≤ row i.val) ∧
        tropicalHiddenInterlaces n (fun i ↦ l.upper i) l.hiddenCoordinates)
    rw [ih,and_comm]
    apply and_congr_left
    intro _
    constructor
    · intro h i
      exact h i.val i.isLt
    · intro h i hi
      exact h ⟨i,hi⟩

/-- The prescribed top particle row fixes the same descending top row as
the inverse staircase and negation chart. -/
theorem ofHiddenCoordinates_mem_fiber_iff {n : ℕ} (x : Fin n → ℤ) (y : TropicalHiddenIndex n → ℤ) :
    ofHiddenCoordinates n (fun i ↦ particleRow x i) y ∈ fiber n x ↔
      tropicalHiddenInterlaces n (fun i ↦ particleRow x i) y := by
  rw [mem_fiber_iff,interlaces_iff_hiddenCoordinates,hiddenCoordinates_ofHiddenCoordinates]
  have hUp : rowParticles n (ofHiddenCoordinates n (fun i ↦ particleRow x i) y).upper = x := by
    funext i
    unfold rowParticles
    rw [upper_ofHiddenCoordinates]
    exact congrFun (rowParticles_particleRow x) i
  simp only [padded_ofHiddenCoordinates,true_and,hUp,and_true]
  have he : (fun i : Fin n ↦ (ofHiddenCoordinates n (fun i ↦ particleRow x i) y).upper i) =
      (fun i : Fin n ↦ particleRow x i) := by
    funext i
    exact upper_ofHiddenCoordinates _ _ i
  rw [he]

end IntegralTropicalTriangle
end HalfSpaceKPZ.Polymer
