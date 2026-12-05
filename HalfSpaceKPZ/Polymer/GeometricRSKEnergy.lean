module

public import HalfSpaceKPZ.Polymer.GeometricRSKPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reciprocal energy of a geometric RSK sweep -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- Reciprocal energy contributed by the cells of a processed rectangle or order ideal. -/
@[expose] noncomputable def grskEnergyOn {m n : ℕ} (D : Finset (Fin m × Fin n)) (w : GRSKRectangle m n) : ℝ :=
  ∑ q ∈ D, grskIncoming w q.1 q.2 / (w q).val

/-- The reciprocal energy of the full array, including the origin term. -/
@[expose] noncomputable def grskReciprocalEnergy {m n : ℕ} (w : GRSKRectangle m n) : ℝ :=
  grskEnergyOn Finset.univ w

private abbrev isNorthOf {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  q.1.val ≠ 0 ∧ (previousIndex q.1, q.2) = p

private abbrev isWestOf {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  q.2.val ≠ 0 ∧ (q.1, previousIndex q.2) = p

private theorem not_isNorthOf_self {m n : ℕ} (p : Fin m × Fin n) : ¬ isNorthOf p p := by
  exact fun h ↦ previousIndex_ne h.1 (congrArg Prod.fst h.2)

private theorem not_isWestOf_self {m n : ℕ} (p : Fin m × Fin n) : ¬ isWestOf p p := by
  exact fun h ↦ previousIndex_ne h.1 (congrArg Prod.snd h.2)

private theorem grskIncoming_update {m n : ℕ} (w : GRSKRectangle m n) (p q : Fin m × Fin n)
    (a : PositiveWeight) :
    grskIncoming (Function.update w p a) q.1 q.2 =
      grskIncoming w q.1 q.2 + (if isNorthOf p q then a.val - (w p).val else 0) +
        (if isWestOf p q then a.val - (w p).val else 0) := by
  have he (x : Fin m × Fin n) :
      (Function.update w p a x).val = (w x).val + (if x = p then a.val - (w p).val else 0) := by
    by_cases hx : x = p
    · subst x
      simp only [Function.update_self, ite_true]
      ring
    · simp [hx]
  by_cases h₁ : q.1.val = 0 <;> by_cases h₂ : q.2.val = 0 <;>
    simp [grskIncoming, isNorthOf, isWestOf, h₁, h₂, he]
  ring

private theorem grskEnergyTerm_update_sub {m n : ℕ} (w : GRSKRectangle m n)
    (p q : Fin m × Fin n) (a : PositiveWeight) :
    grskIncoming (Function.update w p a) q.1 q.2 / (Function.update w p a q).val -
        grskIncoming w q.1 q.2 / (w q).val =
      (if q = p then grskIncoming w p.1 p.2 / a.val - grskIncoming w p.1 p.2 / (w p).val else 0) +
        (if isNorthOf p q then (a.val - (w p).val) / (w q).val else 0) +
        (if isWestOf p q then (a.val - (w p).val) / (w q).val else 0) := by
  rw [grskIncoming_update]
  by_cases hq : q = p
  · subst q
    simp [not_isNorthOf_self, not_isWestOf_self]
  · simp only [hq, ite_false, Function.update_of_ne hq, zero_add]
    split_ifs <;> ring

private theorem grskIncoming_update_self {m n : ℕ} (w : GRSKRectangle m n)
    (p : Fin m × Fin n) (a : PositiveWeight) :
    grskIncoming (Function.update w p a) p.1 p.2 = grskIncoming w p.1 p.2 := by
  simp [grskIncoming_update, not_isNorthOf_self, not_isWestOf_self]

private theorem isNorthOf_imp_le {m n : ℕ} {p q : Fin m × Fin n} (h : isNorthOf p q) : p ≤ q := by
  rw [← h.2]
  exact ⟨Nat.sub_le .., le_rfl⟩

private theorem isWestOf_imp_le {m n : ℕ} {p q : Fin m × Fin n} (h : isWestOf p q) : p ≤ q := by
  rw [← h.2]
  exact ⟨le_rfl, Nat.sub_le ..⟩

private theorem isNorthOf_iff_of_succ {m n : ℕ} {p q b : Fin m × Fin n}
    (hb₁ : b.1.val = p.1.val + 1) (hb₂ : b.2 = p.2) :
    isNorthOf p q ↔ q = b := by
  constructor
  · rintro ⟨hq, he⟩
    apply Prod.ext
    · apply Fin.ext
      have hh := congrArg (fun x : Fin m × Fin n ↦ x.1.val) he
      change q.1.val - 1 = p.1.val at hh
      omega
    · exact (congrArg Prod.snd he).trans hb₂.symm
  · intro he
    subst q
    refine ⟨by omega, Prod.ext ?_ hb₂⟩
    apply Fin.ext
    change b.1.val - 1 = p.1.val
    omega

private theorem isWestOf_iff_of_succ {m n : ℕ} {p q c : Fin m × Fin n}
    (hc₁ : c.1 = p.1) (hc₂ : c.2.val = p.2.val + 1) :
    isWestOf p q ↔ q = c := by
  constructor
  · rintro ⟨hq, he⟩
    apply Prod.ext
    · exact (congrArg Prod.fst he).trans hc₁.symm
    · apply Fin.ext
      have hh := congrArg (fun x : Fin m × Fin n ↦ x.2.val) he
      change q.2.val - 1 = p.2.val at hh
      omega
  · intro he
    subst q
    refine ⟨by omega, Prod.ext hc₁ ?_⟩
    apply Fin.ext
    change c.2.val - 1 = p.2.val
    omega

/-- Changing an array entry changes its own incoming contribution and the two
outgoing contributions into its immediate successors. -/
theorem grskEnergyOn_update_interior {m n : ℕ} (w : GRSKRectangle m n)
    (D : Finset (Fin m × Fin n)) {p b c : Fin m × Fin n} (a : PositiveWeight)
    (hp : p ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (hb₁ : b.1.val = p.1.val + 1) (hb₂ : b.2 = p.2)
    (hc₁ : c.1 = p.1) (hc₂ : c.2.val = p.2.val + 1) :
    grskEnergyOn D (Function.update w p a) - grskEnergyOn D w =
      grskIncoming w p.1 p.2 / a.val - grskIncoming w p.1 p.2 / (w p).val +
        (a.val - (w p).val) / (w b).val + (a.val - (w p).val) / (w c).val := by
  simp only [grskEnergyOn, ← Finset.sum_sub_distrib]
  simp_rw [grskEnergyTerm_update_sub, isNorthOf_iff_of_succ hb₁ hb₂, isWestOf_iff_of_succ hc₁ hc₂]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hp, hb, hc, ite_true]

/-- If a site and its successors are outside the processed order ideal,
scaling its weight by the incoming sum adds exactly its reciprocal input
weight to the energy on the enlarged ideal. -/
theorem grskEnergyOn_insert_scale {m n : ℕ} (w : GRSKRectangle m n)
    (D : Finset (Fin m × Fin n)) (p : Fin m × Fin n) (hD : ∀ q ∈ D, ¬ p ≤ q) :
    let a : PositiveWeight := ⟨(w p).val * grskIncoming w p.1 p.2,
      mul_pos (w p).property (grskIncoming_pos w p.1 p.2)⟩
    grskEnergyOn (insert p D) (Function.update w p a) = grskEnergyOn D w + 1 / (w p).val := by
  dsimp only
  let a : PositiveWeight := ⟨(w p).val * grskIncoming w p.1 p.2,
      mul_pos (w p).property (grskIncoming_pos w p.1 p.2)⟩
  have hp : p ∉ D := fun hp ↦ hD p hp le_rfl
  rw [grskEnergyOn, Finset.sum_insert hp, grskIncoming_update_self, Function.update_self]
  have hsum : (∑ q ∈ D, grskIncoming (Function.update w p a) q.1 q.2 /
      (Function.update w p a q).val) = grskEnergyOn D w := by
    apply Finset.sum_congr rfl
    intro q hq
    have hpq : q ≠ p := fun he ↦ hp (he ▸ hq)
    have hn : ¬ isNorthOf p q := fun he ↦ hD q hq (isNorthOf_imp_le he)
    have hs : ¬ isWestOf p q := fun he ↦ hD q hq (isWestOf_imp_le he)
    simp [Function.update_of_ne hpq, grskIncoming_update, hn, hs]
  change grskIncoming w p.1 p.2 / a.val + _ = _
  rw [hsum]
  have hrec : grskIncoming w p.1 p.2 / a.val = 1 / (w p).val := by
    dsimp [a]
    field_simp [(w p).property.ne', (grskIncoming_pos w p.1 p.2).ne']
  rw [hrec, add_comm]

private theorem grskEnergyOn_update_toggle {m n : ℕ} (w : GRSKRectangle m n)
    (D : Finset (Fin m × Fin n)) {p b c : Fin m × Fin n} (a : PositiveWeight)
    (hp : p ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (hb₁ : b.1.val = p.1.val + 1) (hb₂ : b.2 = p.2)
    (hc₁ : c.1 = p.1) (hc₂ : c.2.val = p.2.val + 1)
    (ha : a.val = (w b).val * (w c).val * grskIncoming w p.1 p.2 /
        ((w p).val * ((w b).val + (w c).val))) :
    grskEnergyOn D (Function.update w p a) = grskEnergyOn D w := by
  apply sub_eq_zero.mp
  rw [grskEnergyOn_update_interior w D a hp hb hc hb₁ hb₂ hc₁ hc₂]
  rw [ha]
  have ha₀ := (w p).property
  have hb₀ := (w b).property
  have hc₀ := (w c).property
  have hS := grskIncoming_pos w p.1 p.2
  field_simp [ha₀.ne', hb₀.ne', hc₀.ne', hS.ne', (add_pos hb₀ hc₀).ne']
  ring

private noncomputable def grskDiagonalPatch {m n : ℕ} (w t : GRSKRectangle m n)
    (i : Fin m) (j : Fin n) (k : ℕ) : GRSKRectangle m n :=
  (List.range k).foldl (fun u r ↦ Function.update u (grskDiagonalCell i j r) (t (grskDiagonalCell i j r))) w

private theorem grskDiagonalPatch_succ {m n : ℕ} (w t : GRSKRectangle m n) (i : Fin m) (j : Fin n)
    (k : ℕ) : grskDiagonalPatch w t i j (k + 1) =
      Function.update (grskDiagonalPatch w t i j k) (grskDiagonalCell i j k) (t (grskDiagonalCell i j k)) := by
  rw [grskDiagonalPatch, List.range_succ, List.foldl_append]
  rfl

private theorem grskDiagonalPatch_apply {m n : ℕ} (w t : GRSKRectangle m n) (i : Fin m) (j : Fin n)
    (k : ℕ) (p : Fin m × Fin n) : grskDiagonalPatch w t i j k p =
      if p ∈ (Finset.range k).image (grskDiagonalCell i j) then t p else w p := by
  induction k with
  | zero => simp [grskDiagonalPatch]
  | succ k ih =>
    rw [grskDiagonalPatch_succ]
    by_cases he : p = grskDiagonalCell i j k
    · subst p
      rw [Function.update_self, ite_eq_left (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)]
    · have hr : Finset.range (k + 1) = insert k (Finset.range k) := by
        ext r
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      rw [Function.update_of_ne he, ih, hr, Finset.image_insert]
      simp [he]

private theorem grskDiagonalPatch_off_diagonal {m n : ℕ} (w t : GRSKRectangle m n) (i : Fin m) (j : Fin n)
    {k : ℕ} (hk : k ≤ min i.val j.val + 1) {p : Fin m × Fin n}
    (hp : grskDiagonal p ≠ grskDiagonal (i, j)) : grskDiagonalPatch w t i j k p = w p := by
  rw [grskDiagonalPatch_apply, ite_eq_right]
  rw [Finset.mem_image]
  rintro ⟨r, hr, rfl⟩
  exact hp (grskDiagonalCell_diagonal i j (by have h := Finset.mem_range.mp hr; omega))

private theorem grskDiagonalPatch_unchanged_current {m n : ℕ} (w t : GRSKRectangle m n)
    (i : Fin m) (j : Fin n) {k : ℕ} (hk : k ≤ min i.val j.val) :
    grskDiagonalPatch w t i j k (grskDiagonalCell i j k) = w (grskDiagonalCell i j k) := by
  rw [grskDiagonalPatch_apply, ite_eq_right]
  rw [Finset.mem_image]
  rintro ⟨r, hr, he⟩
  have hr' := Finset.mem_range.mp hr
  have h₁ := (le_min_iff.mp hk).1
  have he' := congrArg (fun p : Fin m × Fin n ↦ p.1.val) he
  change i.val - r = i.val - k at he'
  omega

private theorem grskIncoming_congr_diagonals {m n : ℕ} {w t : GRSKRectangle m n}
    (p : Fin m × Fin n) (h : ∀ q, grskDiagonal q ≠ grskDiagonal p → w q = t q) :
    grskIncoming w p.1 p.2 = grskIncoming t p.1 p.2 := by
  have hn (hn : p.1.val ≠ 0) : w (previousIndex p.1, p.2) = t (previousIndex p.1, p.2) := by
    apply h
    simp only [grskDiagonal, previousIndex_val_int hn]
    omega
  have hs (hs : p.2.val ≠ 0) : w (p.1, previousIndex p.2) = t (p.1, previousIndex p.2) := by
    apply h
    simp only [grskDiagonal, previousIndex_val_int hs]
    omega
  by_cases hi : p.1.val = 0 <;> by_cases hj : p.2.val = 0 <;> simp [grskIncoming, hi, hj, hn, hs]

private theorem grskDiagonal_zero_cell {m n : ℕ} (i : Fin m) (j : Fin n) :
    grskDiagonalCell i j 0 = (i, j) := Prod.ext (Fin.ext (Nat.sub_zero _)) (Fin.ext (Nat.sub_zero _))

private theorem grskDiagonal_next_cell {m n : ℕ} (i : Fin m) (j : Fin n) (k : ℕ) :
    (previousIndex (grskDiagonalCell i j k).1, previousIndex (grskDiagonalCell i j k).2) =
      grskDiagonalCell i j (k + 1) := by
  apply Prod.ext <;> apply Fin.ext <;> exact Nat.sub_sub ..

private theorem grskInsert_eq_diagonalPatch {m n : ℕ} (w : GRSKRectangle m n) (i : Fin m) (j : Fin n) :
    grskInsert i j w = grskDiagonalPatch w (grskInsert i j w) i j (min i.val j.val + 1) := by
  funext q
  by_cases hq : grskDiagonal q = grskDiagonal (i, j)
  · by_cases hle : q ≤ (i, j)
    · change q.1.val ≤ i.val ∧ q.2.val ≤ j.val at hle
      let k := i.val - q.1.val
      have hk : k = j.val - q.2.val := by
        simp only [grskDiagonal] at hq
        omega
      have hkr : k ≤ min i.val j.val := by
        exact le_min (Nat.sub_le ..) (by rw [hk]; exact Nat.sub_le ..)
      have hq' : grskDiagonalCell i j k = q := by
        apply Prod.ext <;> apply Fin.ext
        · change i.val - k = q.1.val
          omega
        · change j.val - k = q.2.val
          omega
      rw [grskDiagonalPatch_apply,
        ite_eq_left (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hq'⟩)]
    · have houtside := grskSweep_of_outside [(i, j)] q (by simpa using hle) w
      change grskInsert i j w q = w q at houtside
      rw [houtside, grskDiagonalPatch_apply, ite_eq_right]
      rw [Finset.mem_image]
      rintro ⟨k, _, rfl⟩
      exact hle ⟨Nat.sub_le .., Nat.sub_le ..⟩
  · rw [grskInsert_off_diagonal _ _ _ _ hq, grskDiagonalPatch_off_diagonal _ _ _ _ le_rfl hq]

/-- Inserting a cell into the processed ideal adds its reciprocal input
weight to the energy. -/
theorem grskEnergyOn_insert {m n : ℕ} (w : GRSKRectangle m n) (D : Finset (Fin m × Fin n))
    (i : Fin m) (j : Fin n) (hD : ∀ q ∈ D, ¬ (i, j) ≤ q)
    (hprev : ∀ q, q ≤ (i, j) → q ≠ (i, j) → q ∈ D) :
    grskEnergyOn (insert (i, j) D) (grskInsert i j w) = grskEnergyOn D w + 1 / (w (i, j)).val := by
  let t := grskInsert i j w
  let Q (r : ℕ) := grskDiagonalCell i j r
  let P (r : ℕ) := grskDiagonalPatch w t i j r
  let E := insert (i, j) D
  have ht : t = P (min i.val j.val + 1) := grskInsert_eq_diagonalPatch w i j
  have henergy (k : ℕ) (hk : k ≤ min i.val j.val) :
      grskEnergyOn E (P (k + 1)) = grskEnergyOn D w + 1 / (w (i, j)).val := by
    induction k with
    | zero =>
      have hpatch : P 1 = Function.update w (i, j) (t (i, j)) := by
        exact (grskDiagonalPatch_succ w t i j 0).trans
          (by rw [grskDiagonal_zero_cell]; rfl)
      rw [hpatch]
      have hval : t (i, j) = ⟨(w (i, j)).val * grskIncoming w i j,
          mul_pos (w (i, j)).property (grskIncoming_pos w i j)⟩ :=
        Subtype.ext (grskInsert_se w i j)
      rw [hval]
      exact grskEnergyOn_insert_scale w D (i, j) hD
    | succ k ih =>
      let v := P (k + 1)
      let p := Q k
      let a := Q (k + 1)
      let b := (p.1, previousIndex p.2)
      let c := (previousIndex p.1, p.2)
      have hk₀ : k ≤ min i.val j.val := by omega
      have hki := (le_min_iff.mp hk).1
      have hkj := (le_min_iff.mp hk).2
      have hp₁ : p.1.val ≠ 0 := by change i.val - k ≠ 0; omega
      have hp₂ : p.2.val ≠ 0 := by change j.val - k ≠ 0; omega
      have ha : a ∈ E := Finset.mem_insert_of_mem (hprev a ⟨Nat.sub_le .., Nat.sub_le ..⟩ (by
        intro he
        have hh := congrArg (fun q : Fin m × Fin n ↦ q.1.val) he
        change i.val - (k + 1) = i.val at hh
        omega))
      have hb : b ∈ E := Finset.mem_insert_of_mem (hprev b
        ⟨Nat.sub_le .., (Nat.sub_le ..).trans (Nat.sub_le ..)⟩ (by
          intro he
          have hh := congrArg (fun q : Fin m × Fin n ↦ q.2.val) he
          change j.val - k - 1 = j.val at hh
          omega))
      have hc : c ∈ E := Finset.mem_insert_of_mem (hprev c
        ⟨(Nat.sub_le ..).trans (Nat.sub_le ..), Nat.sub_le ..⟩ (by
          intro he
          have hh := congrArg (fun q : Fin m × Fin n ↦ q.1.val) he
          change i.val - k - 1 = i.val at hh
          omega))
      have hnext : (previousIndex p.1, previousIndex p.2) = a := grskDiagonal_next_cell i j k
      have hb₁ : b.1.val = a.1.val + 1 := by change i.val - k = i.val - (k + 1) + 1; omega
      have hb₂ : b.2 = a.2 := by
        change previousIndex p.2 = a.2
        exact congrArg Prod.snd hnext
      have hc₁ : c.1 = a.1 := by
        change previousIndex p.1 = a.1
        exact congrArg Prod.fst hnext
      have hc₂ : c.2.val = a.2.val + 1 := by change j.val - k = j.val - (k + 1) + 1; omega
      have hdp : grskDiagonal p = grskDiagonal (i, j) := grskDiagonalCell_diagonal i j hk₀
      have hda : grskDiagonal a = grskDiagonal (i, j) := grskDiagonalCell_diagonal i j hk
      have hdb : grskDiagonal b ≠ grskDiagonal (i, j) := by
        rw [← hdp]
        simp only [grskDiagonal, b, previousIndex_val_int hp₂]
        omega
      have hdc : grskDiagonal c ≠ grskDiagonal (i, j) := by
        rw [← hdp]
        simp only [grskDiagonal, c, previousIndex_val_int hp₁]
        omega
      have hvb : v b = w b := grskDiagonalPatch_off_diagonal w t i j (by omega) hdb
      have hvc : v c = w c := grskDiagonalPatch_off_diagonal w t i j (by omega) hdc
      have hva : v a = w a := grskDiagonalPatch_unchanged_current w t i j hk
      have hI : grskIncoming v a.1 a.2 = grskIncoming w a.1 a.2 := by
        apply grskIncoming_congr_diagonals a
        intro q hq
        rw [hda] at hq
        exact grskDiagonalPatch_off_diagonal w t i j (by omega) hq
      have hval : (t a).val = (v b).val * (v c).val * grskIncoming v a.1 a.2 /
          ((v a).val * ((v b).val + (v c).val)) := by
        rw [hvb, hvc, hva, hI]
        have h := grskInsert_existing_diagonal w i j hk
        change (t a).val = (w c).val * (w b).val * grskIncoming w a.1 a.2 /
          ((w a).val * grskIncoming w p.1 p.2) at h
        have hIprev : grskIncoming w p.1 p.2 = (w c).val + (w b).val := by
          simp only [grskIncoming, hp₁, hp₂, ite_false, b, c]
        rw [h, hIprev, mul_comm (w c).val (w b).val, add_comm (w c).val (w b).val]
      have he := grskEnergyOn_update_toggle v E (t a) ha hb hc hb₁ hb₂ hc₁ hc₂ hval
      change grskEnergyOn E (P ((k + 1) + 1)) = _
      rw [show P ((k + 1) + 1) = Function.update v a (t a) from grskDiagonalPatch_succ w t i j _, he]
      exact ih hk₀
  change grskEnergyOn E t = _
  rw [ht]
  exact henergy _ le_rfl

private theorem grskEnergyOn_rowMajor_aux {m n : ℕ} (w : GRSKRectangle m n)
    (A L : List (Fin m × Fin n)) (hAL : A ++ L = grskRowMajor m n) :
    grskEnergyOn (A ++ L).toFinset (grskSweep (A ++ L) w) =
      grskEnergyOn A.toFinset (grskSweep A w) + ∑ q ∈ L.toFinset, 1 / (w q).val := by
  classical
  induction L generalizing A with
  | nil => simp
  | cons p L ih =>
    have hPair : (A ++ p :: L).Pairwise (fun q r ↦ ¬ r ≤ q) := by
      rw [hAL]
      exact pairwise_grskRowMajor m n
    have hA (q : Fin m × Fin n) (hq : q ∈ A.toFinset) : ¬ p ≤ q :=
      (List.pairwise_append.mp hPair).2.2 q (List.mem_toFinset.mp hq) p (List.mem_cons_self ..)
    have hp (q : Fin m × Fin n) (hq : q ≤ p) (hne : q ≠ p) : q ∈ A.toFinset := by
      apply List.mem_toFinset.mpr
      have hmem := mem_grskRowMajor q
      rw [← hAL, List.mem_append, List.mem_cons] at hmem
      rcases hmem with h | h | h
      · exact h
      · exact (hne h).elim
      · exact ((List.pairwise_cons.mp (List.pairwise_append.mp hPair).2.1).1 q h hq).elim
    have hpL : p ∉ L.toFinset := fun h ↦
      ((List.pairwise_cons.mp (List.pairwise_append.mp hPair).2.1).1 p (List.mem_toFinset.mp h)) le_rfl
    have hinput : grskSweep A w p = w p := grskSweep_of_outside A p
      (fun q hq ↦ hA q (List.mem_toFinset.mpr hq)) w
    have hstep : grskEnergyOn (insert p A.toFinset) (grskInsert p.1 p.2 (grskSweep A w)) =
        grskEnergyOn A.toFinset (grskSweep A w) + 1 / (w p).val := by
      rw [← hinput]
      exact grskEnergyOn_insert (grskSweep A w) A.toFinset p.1 p.2 hA hp
    have hAL' : (A ++ [p]) ++ L = grskRowMajor m n := by simpa using hAL
    rw [show A ++ p :: L = (A ++ [p]) ++ L from by simp, ih _ hAL']
    have hD : (A ++ [p]).toFinset = insert p A.toFinset := by ext q; simp
    have hsweep : grskSweep (A ++ [p]) w = grskInsert p.1 p.2 (grskSweep A w) := by
      simp only [grskSweep, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hD, hsweep, hstep, List.toFinset_cons, Finset.sum_insert hpL, add_assoc]

/-- Geometric RSK sends the sum of the reciprocal input weights to the
incoming-edge energy of its output. -/
theorem grskReciprocalEnergy_geometricRSKRectangle {m n : ℕ} (w : GRSKRectangle m n) :
    grskReciprocalEnergy (geometricRSKRectangle m n w) = ∑ q : Fin m × Fin n, 1 / (w q).val := by
  have h := grskEnergyOn_rowMajor_aux w [] (grskRowMajor m n) rfl
  have heq : (grskRowMajor m n).toFinset = Finset.univ := by
    ext q
    exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ List.mem_toFinset.mpr (mem_grskRowMajor q)⟩
  simp only [List.nil_append, List.toFinset_nil, grskEnergyOn, Finset.sum_empty, zero_add, heq] at h
  have hsweep : grskSweep (grskRowMajor m n) w = geometricRSKRectangle m n w := by
    rw [grskSweep, grskRowMajor, List.foldl_flatMap, geometricRSKRectangle_apply]
    simp only [List.foldl_map]
  rw [hsweep] at h
  exact h

end HalfSpaceKPZ.Polymer
