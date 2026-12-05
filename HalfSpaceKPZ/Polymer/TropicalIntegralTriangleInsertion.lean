module

public import HalfSpaceKPZ.Polymer.TropicalIntegralAdjacentRouting

/-! # One-letter insertion on an integral interlacing triangle of any width -/

public section

namespace HalfSpaceKPZ.Polymer

/-- A triangle consists of an upper row and its triangle of shorter rows.
Only the first `n` entries of the upper row of width `n` affect interlacing. -/
inductive IntegralTropicalTriangle : ℕ → Type
  | empty : IntegralTropicalTriangle 0
  | addRow {n : ℕ} : IntegralTropicalTriangle n → (ℕ → ℤ) → IntegralTropicalTriangle (n+1)

namespace IntegralTropicalTriangle

/-- Every row is presented as an integral sequence. -/
@[expose] def upper : {n : ℕ} → IntegralTropicalTriangle n → ℕ → ℤ
  | 0, .empty => fun _ ↦ 0
  | _+1, .addRow _ row => row

/-- The rows are weakly interlaced in descending order. -/
@[expose] def Interlaces : {n : ℕ} → IntegralTropicalTriangle n → Prop
  | 0, .empty => True
  | n+1, .addRow lower row => lower.Interlaces ∧ integralAdjacentInterlaces n row lower.upper

/-- Insert a letter in the order given by the adjacent Pitman stages. -/
@[expose] def insert : {n : ℕ} → IntegralTropicalTriangle n → Fin n →
    IntegralTropicalTriangle n × Fin n
  | 0, .empty, i => Fin.elim0 i
  | _+1, .addRow lower row, i =>
    Fin.cases (.addRow lower (integralRowModify row 0 1),0)
      (fun j ↦
        let p := lower.insert j
        let k := integralAdjacentRoute row lower.upper (some p.2)
        (.addRow p.1 (integralRowModify row k.val 1),k)) i

/-- Invert insertion using the marked removable position in the upper row. -/
@[expose] def remove : {n : ℕ} → IntegralTropicalTriangle n → Fin n →
    IntegralTropicalTriangle n × Fin n
  | 0, .empty, i => Fin.elim0 i
  | _+1, .addRow lower row, k =>
    match integralAdjacentUnroute row lower.upper k with
    | none => (.addRow lower (integralRowModify row k.val (-1)),0)
    | some j =>
      let p := lower.remove j
      (.addRow p.1 (integralRowModify row k.val (-1)),p.2.succ)

@[simp] theorem upper_addRow {n : ℕ} (lower : IntegralTropicalTriangle n) (row : ℕ → ℤ) :
    (.addRow lower row : IntegralTropicalTriangle (n+1)).upper = row := rfl

theorem upper_weaklyDescending {n : ℕ} (x : IntegralTropicalTriangle n) (h : x.Interlaces) :
    ∀ i, i+1 < n → x.upper (i+1) ≤ x.upper i := by
  cases x with
  | empty => intro i hi; omega
  | @addRow n l row =>
    intro i hi
    have hn : i < n := by omega
    have h1 := h.2 i hn
    change row (i+1) ≤ row i
    omega

theorem upper_insert {n : ℕ} (x : IntegralTropicalTriangle n) (i : Fin n) :
    (x.insert i).1.upper = integralRowModify x.upper (x.insert i).2.val 1 := by
  cases x with
  | empty => exact Fin.elim0 i
  | @addRow n l row =>
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

theorem upper_remove {n : ℕ} (x : IntegralTropicalTriangle n) (i : Fin n) :
    (x.remove i).1.upper = integralRowModify x.upper i.val (-1) := by
  cases x with
  | empty => exact Fin.elim0 i
  | @addRow n l row =>
    cases hj : integralAdjacentUnroute row l.upper i <;> simp only [remove,hj,upper_addRow]

private theorem lowerCanInsert_of_modified_descending {n : ℕ} {row : ℕ → ℤ} {j : Fin n}
    (h : ∀ i, i+1 < n → integralRowModify row j.val 1 (i+1) ≤ integralRowModify row j.val 1 i) :
    integralRowCanInsert row j.val := by
  intro i hi
  have hAt := h i (hi.symm ▸ j.isLt)
  rw [hi,integralRowModify_same,integralRowModify_of_ne row (by omega)] at hAt
  omega

/-- Insertion produces a valid interlacing triangle and a removable mark. -/
theorem insert_valid {n : ℕ} (x : IntegralTropicalTriangle n) (i : Fin n) (h : x.Interlaces) :
    (x.insert i).1.Interlaces ∧
      ∀ j, j = (x.insert i).2.val → j+1 < n → (x.insert i).1.upper (j+1) < (x.insert i).1.upper j := by
  induction x with
  | empty => exact Fin.elim0 i
  | @addRow n l row ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (IntegralTropicalTriangle.addRow l (integralRowModify row 0 1)).Interlaces ∧ _
      refine ⟨⟨h.1, integralAdjacentRoute_interlaces h.2 none (fun _ hFalse ↦ nomatch hFalse)⟩,?_⟩
      intro k hk hk'
      have hk₀ : k = 0 := hk
      subst k
      have h0 : 0 < n := by omega
      exact integralAdjacentRoute_canRemove h.2 none h0
    · let p := l.insert j
      let k := integralAdjacentRoute row l.upper (some p.2)
      change (IntegralTropicalTriangle.addRow p.1 (integralRowModify row k.val 1)).Interlaces ∧
        ∀ t, t = k.val → t+1 < n+1 →
          integralRowModify row k.val 1 (t+1) < integralRowModify row k.val 1 t
      have hNew : p.1.Interlaces := (ih j h.1).1
      have hUp : p.1.upper = integralRowModify l.upper p.2.val 1 := upper_insert l j
      have hDesc := upper_weaklyDescending p.1 hNew
      rw [hUp] at hDesc
      have hInsert := lowerCanInsert_of_modified_descending hDesc
      have hI : integralAdjacentInterlaces n (integralRowModify row k.val 1) p.1.upper := by
        rw [hUp]
        exact integralAdjacentRoute_interlaces h.2 (some p.2)
          (fun i hi ↦ Option.some.inj hi ▸ hInsert)
      refine ⟨⟨hNew,hI⟩,?_⟩
      intro t ht ht'
      subst t
      exact integralAdjacentRoute_canRemove h.2 (some p.2) (by omega)

/-- Removing a legal marked box preserves interlacing at every row. -/
theorem remove_interlaces {n : ℕ} (x : IntegralTropicalTriangle n) (i : Fin n) (h : x.Interlaces)
    (hi : i.val+1 < n → x.upper (i.val+1) < x.upper i.val) : (x.remove i).1.Interlaces := by
  induction x with
  | empty => exact Fin.elim0 i
  | @addRow n l row ih =>
    have hCan : integralRowCanRemove n row i.val := fun h' ↦ hi (by omega)
    have hInt := integralAdjacentUnroute_interlaces h.2 i hCan
    cases hj : integralAdjacentUnroute row l.upper i with
    | none =>
      simp only [remove,hj]
      exact ⟨h.1,by simpa only [hj,integralLowerRowModify_none] using hInt⟩
    | some j =>
      simp only [remove,hj]
      have hCan' := integralAdjacentUnroute_canRemove h.2 i hCan j hj
      refine ⟨ih j h.1 hCan',?_⟩
      rw [upper_remove]
      simpa only [hj,integralLowerRowModify_some] using hInt

/-- Removing the marked output of insertion recovers both inputs. -/
theorem remove_insert {n : ℕ} (x : IntegralTropicalTriangle n) (i : Fin n)
    (h : x.Interlaces) : (x.insert i).1.remove (x.insert i).2 = (x,i) := by
  induction x with
  | empty => exact Fin.elim0 i
  | @addRow n l row ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (IntegralTropicalTriangle.addRow l (integralRowModify row 0 1)).remove 0 = _
      have hRoute : integralAdjacentUnroute (integralRowModify row 0 1) l.upper
          (0 : Fin (n+1)) = none := integralAdjacentUnroute_route h.2 none
      simp only [remove,hRoute,show (0 : Fin (n+1)).val = 0 from rfl,
        integralRowModify_cancel]
    · let p := l.insert j
      let k := integralAdjacentRoute row l.upper (some p.2)
      change (IntegralTropicalTriangle.addRow p.1 (integralRowModify row k.val 1)).remove k =
        (.addRow l row,j.succ)
      have hRoute : integralAdjacentUnroute (integralRowModify row k.val 1) p.1.upper k =
          some p.2 := by
        rw [show p.1.upper = _ from upper_insert l j]
        exact integralAdjacentUnroute_route h.2 (some p.2)
      have hPrev : p.1.remove p.2 = (l,j) := ih j h.1
      simp only [remove,hRoute,hPrev,integralRowModify_cancel]

/-- Inserting the recovered letter restores a legally marked triangle. -/
theorem insert_remove {n : ℕ} (x : IntegralTropicalTriangle n) (k : Fin n)
    (h : x.Interlaces) (hk : k.val+1 < n → x.upper (k.val+1) < x.upper k.val) :
    (x.remove k).1.insert (x.remove k).2 = (x,k) := by
  induction x with
  | empty => exact Fin.elim0 k
  | @addRow n l row ih =>
    have hCan : integralRowCanRemove n row k.val := fun h' ↦ hk (by omega)
    have hr := integralAdjacentRoute_unroute h.2 k
    have hCancel : integralRowModify (integralRowModify row k.val (-1)) k.val 1 = row := by
      simpa only [show -(-1 : ℤ) = 1 by decide] using integralRowModify_cancel row k.val (-1)
    cases hj : integralAdjacentUnroute row l.upper k with
    | none =>
      simp only [hj,integralAdjacentRoute] at hr
      subst k
      simp only [remove,hj]
      change (addRow l (integralRowModify (integralRowModify row 0 (-1)) 0 1),0) = _
      change integralRowModify (integralRowModify row 0 (-1)) 0 1 = row at hCancel
      rw [hCancel]
    | some j =>
      have hjCan := integralAdjacentUnroute_canRemove h.2 k hCan j hj
      let p := l.remove j
      have hp : p.1.insert p.2 = (l,j) := ih j h.1 hjCan
      have hUpper : p.1.upper = integralRowModify l.upper j.val (-1) := upper_remove l j
      simp only [hj,integralLowerRowModify_some] at hr
      simp only [remove,hj]
      change
        (addRow (p.1.insert p.2).1
          (integralRowModify (integralRowModify row k.val (-1))
            (integralAdjacentRoute (integralRowModify row k.val (-1)) p.1.upper
              (some (p.1.insert p.2).2)).val 1),
         integralAdjacentRoute (integralRowModify row k.val (-1)) p.1.upper
           (some (p.1.insert p.2).2)) = (addRow l row,k)
      rw [hp,hUpper,hr,hCancel]

end IntegralTropicalTriangle
end HalfSpaceKPZ.Polymer
