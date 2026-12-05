module

public import HalfSpaceKPZ.Polymer.GeometricRSKDiagonal
import Mathlib.Data.List.Permutation

/-! # Reading rectangular prefixes during a geometric RSK sweep -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- Apply the listed geometric RSK insertions in order. -/
@[expose] noncomputable def grskSweep {m n : ℕ} (L : List (Fin m × Fin n))
    (w : GRSKRectangle m n) : GRSKRectangle m n :=
  L.foldl (fun a p ↦ grskInsert p.1 p.2 a) w

/-- Restricting a linear extension to a rectangular prefix preserves its
output on the corner diagonal whenever the deleted insertions lie on other
diagonals. The rectangular prefix can be moved to the start of the order. -/
theorem grskSweep_filter_of_off_diagonal {m n : ℕ} (L : List (Fin m × Fin n))
    (hL : L.Pairwise (fun i j ↦ ¬ j ≤ i))
    (p a : Fin m × Fin n) (hd : ∀ q ∈ L, ¬ q ≤ p → grskDiagonal q ≠ grskDiagonal a)
    (w : GRSKRectangle m n) :
    grskSweep L w a = grskSweep (L.filter (fun q ↦ decide (q ≤ p))) w a := by
  let keep := L.filter (fun q ↦ decide (q ≤ p))
  let rest := L.filter (fun q ↦ !decide (q ≤ p))
  have hp : L.Perm (keep ++ rest) := (List.filter_append_perm ..).symm
  have hm : (keep ++ rest).Pairwise (fun i j ↦ ¬ j ≤ i) := by
    rw [List.pairwise_append]
    refine ⟨hL.sublist (List.filter_sublist ..), hL.sublist (List.filter_sublist ..), ?_⟩
    intro q hq r hr hrq
    have hq' : q ≤ p := of_decide_eq_true (List.mem_filter.mp hq).2
    have hr' : ¬ r ≤ p := by simpa using (List.mem_filter.mp hr).2
    exact hr' (hrq.trans hq')
  unfold grskSweep
  rw [grskSweep_eq_of_linearExtensions L (keep ++ rest) hp hL hm, List.foldl_append]
  change grskSweep rest (grskSweep keep w) a = grskSweep keep w a
  have hall (q : Fin m × Fin n) (hq : q ∈ rest) : grskDiagonal a ≠ grskDiagonal q := by
    exact (hd q (List.mem_filter.mp hq).1 (by simpa using (List.mem_filter.mp hq).2)).symm
  generalize grskSweep keep w = u
  clear_value rest
  clear * - hall
  induction rest generalizing u with
  | nil => rfl
  | cons q rest ih =>
    rw [grskSweep, List.foldl_cons]
    change grskSweep rest (grskInsert q.1 q.2 u) a = u a
    rw [ih (fun r hr ↦ hall r (List.mem_cons_of_mem q hr))]
    exact grskInsert_off_diagonal _ _ _ _ (hall q (List.mem_cons_self ..))

theorem grskSweep_filter_prefix {m n : ℕ} (L : List (Fin m × Fin n))
    (hL : L.Pairwise (fun i j ↦ ¬ j ≤ i))
    (p a : Fin m × Fin n) (ha : grskDiagonal a = grskDiagonal p)
    (hd : ∀ q ∈ L, ¬ q ≤ p → grskDiagonal q ≠ grskDiagonal p)
    (w : GRSKRectangle m n) :
    grskSweep L w a = grskSweep (L.filter (fun q ↦ decide (q ≤ p))) w a :=
  grskSweep_filter_of_off_diagonal L hL p a (fun q hq hp he ↦ hd q hq hp (he.trans ha)) w

/-- A coordinate strictly outside a rectangular prefix retains its input
weight throughout the prefix sweep. -/
theorem grskSweep_of_outside {m n : ℕ} (L : List (Fin m × Fin n))
    (q : Fin m × Fin n) (h : ∀ p ∈ L, ¬ q ≤ p) (w : GRSKRectangle m n) :
    grskSweep L w q = w q := by
  have hlocal (w : GRSKRectangle m n) (p : Fin m × Fin n) (hp : ¬ q ≤ p) :
      grskInsert p.1 p.2 w q = w q := by
    unfold grskInsert
    generalize List.range (min p.1.val p.2.val + 1) = S
    suffices ∀ T : GRSKRectangle m n ≃ GRSKRectangle m n,
        (S.foldl (fun A k ↦ A.trans (grskLocalMove
          (grskDiagonalCell p.1 p.2 k).1 (grskDiagonalCell p.1 p.2 k).2)) T) w q = T w q
      from this (Equiv.refl _)
    intro T
    induction S generalizing T with
    | nil => rfl
    | cons r S ih =>
      simp only [List.foldl_cons, ih, Equiv.trans_apply]
      apply grskLocalMove_of_ne
      · intro he
        apply hp
        rw [he]
        exact ⟨Nat.sub_le .., Nat.sub_le ..⟩
      · intro he
        apply hp
        rw [he]
        exact ⟨(Nat.sub_le ..).trans (Nat.sub_le ..), (Nat.sub_le ..).trans (Nat.sub_le ..)⟩
  induction L generalizing w with
  | nil => rfl
  | cons p L ih =>
    rw [grskSweep, List.foldl_cons]
    change grskSweep L (grskInsert p.1 p.2 w) q = w q
    rw [ih (fun s hs ↦ h s (List.mem_cons_of_mem p hs))]
    exact hlocal w p (h p (List.mem_cons_self ..))

/-- Row-major enumeration of the rectangle. -/
@[expose] def grskRowMajor (m n : ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange n).map (i, ·)

theorem mem_grskRowMajor {m n : ℕ} (p : Fin m × Fin n) : p ∈ grskRowMajor m n := by
  simp [grskRowMajor]

/-- The order between cells in a row-major enumeration. -/
@[expose] def grskLexLess {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

instance {m n : ℕ} (p q : Fin m × Fin n) : Decidable (grskLexLess p q) :=
  inferInstanceAs (Decidable (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2))

private theorem grskLexLess_asymm {m n : ℕ} {p q : Fin m × Fin n} (h : grskLexLess p q) :
    ¬ grskLexLess q p := by
  unfold grskLexLess at *
  omega

private theorem grskLexLess_ne {m n : ℕ} {p q : Fin m × Fin n} (h : grskLexLess p q) :
    p ≠ q := by
  intro he
  subst q
  exact grskLexLess_asymm h h

theorem pairwise_grskRowMajor_lex (m n : ℕ) :
    (grskRowMajor m n).Pairwise grskLexLess := by
  have h (k : ℕ) : (List.finRange k).Pairwise (· < ·) := by
    rw [List.finRange, List.pairwise_ofFn]
    exact fun _ _ hp ↦ hp
  rw [grskRowMajor, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    rw [List.pairwise_map]
    exact (h n).imp (fun hab ↦ Or.inr ⟨rfl, hab⟩)
  · apply (h m).imp
    intro i j hij p hp q hq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
    exact Or.inl hij

theorem pairwise_grskRowMajor (m n : ℕ) :
    (grskRowMajor m n).Pairwise (fun p q ↦ ¬ q ≤ p) := by
  apply (pairwise_grskRowMajor_lex m n).imp
  intro p q hp hq
  unfold grskLexLess at hp
  change q.1 ≤ p.1 ∧ q.2 ≤ p.2 at hq
  omega

/-- The state immediately before the specified cell is inserted. -/
@[expose] noncomputable def grskBefore {m n : ℕ} (w : GRSKRectangle m n)
    (p : Fin m × Fin n) : GRSKRectangle m n :=
  grskSweep ((grskRowMajor m n).filter fun q ↦ decide (grskLexLess q p)) w

/-- Sweep only the rectangle with northwest corner at the origin and
southeast corner at the specified cell. -/
@[expose] noncomputable def grskPrefix {m n : ℕ} (w : GRSKRectangle m n)
    (p : Fin m × Fin n) : GRSKRectangle m n :=
  grskSweep ((grskRowMajor m n).filter fun q ↦ decide (q ≤ p)) w

private theorem grskRowMajor_through {m n : ℕ} (p : Fin m × Fin n) :
    (grskRowMajor m n).filter (fun q ↦ decide (grskLexLess q p ∨ q = p)) =
      (grskRowMajor m n).filter (fun q ↦ decide (grskLexLess q p)) ++ [p] := by
  have h := pairwise_grskRowMajor_lex m n
  obtain ⟨L, R, hLR⟩ := List.append_of_mem (mem_grskRowMajor p)
  rw [hLR] at h ⊢
  obtain ⟨_, hR, hL⟩ := List.pairwise_append.mp h
  obtain ⟨hpR, _⟩ := List.pairwise_cons.mp hR
  have hL' : ∀ q ∈ L, grskLexLess q p := fun q hq ↦ hL q hq p (List.mem_cons_self ..)
  have hR' (q : Fin m × Fin n) (hq : q ∈ R) : ¬ (grskLexLess q p ∨ q = p) :=
    fun he ↦ he.elim (grskLexLess_asymm (hpR q hq)) (Ne.symm (grskLexLess_ne (hpR q hq)))
  have hpp : ¬ grskLexLess p p := fun hp ↦ grskLexLess_ne hp rfl
  simp only [List.filter_append, List.filter_cons]
  rw [List.filter_eq_self.mpr (fun q hq ↦ decide_eq_true (Or.inl (hL' q hq))),
    List.filter_eq_self.mpr (fun q hq ↦ decide_eq_true (hL' q hq)),
    List.filter_eq_nil_iff.2 (fun q hq ↦ by simpa using hR' q hq),
    List.filter_eq_nil_iff.2 (fun q hq ↦ by simpa using
      (fun he : grskLexLess q p ↦ hR' q hq (Or.inl he)))]
  simp [hpp]

theorem grskBefore_input {m n : ℕ} (w : GRSKRectangle m n) (p : Fin m × Fin n) :
    grskBefore w p p = w p := by
  apply grskSweep_of_outside
  intro q hq h
  have hq' := of_decide_eq_true (List.mem_filter.mp hq).2
  unfold grskLexLess at hq'
  change p.1 ≤ q.1 ∧ p.2 ≤ q.2 at h
  omega

/-- The output of a newly inserted diagonal equals its rectangular-prefix
output. Later inputs from earlier rows have no effect on this diagonal. -/
theorem grskInsert_before_eq_prefix {m n : ℕ} (w : GRSKRectangle m n)
    (p a : Fin m × Fin n) (ha : grskDiagonal a = grskDiagonal p) :
    grskInsert p.1 p.2 (grskBefore w p) a = grskPrefix w p a := by
  let L := (grskRowMajor m n).filter (fun q ↦ decide (grskLexLess q p ∨ q = p))
  have hL : L.Pairwise (fun q r ↦ ¬ r ≤ q) :=
    (pairwise_grskRowMajor m n).sublist (List.filter_sublist ..)
  have hd (q : Fin m × Fin n) (hq : q ∈ L) (hn : ¬ q ≤ p) : grskDiagonal q ≠ grskDiagonal p := by
    have he := of_decide_eq_true (List.mem_filter.mp hq).2
    change ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) at hn
    rcases he with hp | rfl
    · unfold grskLexLess at hp
      unfold grskDiagonal
      omega
    · exact (hn ⟨le_refl _, le_refl _⟩).elim
  have hfilter : L.filter (fun q ↦ decide (q ≤ p)) =
      (grskRowMajor m n).filter (fun q ↦ decide (q ≤ p)) := by
    unfold L
    rw [List.filter_filter]
    congr 1
    funext q
    by_cases hq : q ≤ p
    · change q.1 ≤ p.1 ∧ q.2 ≤ p.2 at hq
      have he : grskLexLess q p ∨ q = p := by
        obtain ⟨h₁, h₂⟩ := hq
        rcases lt_or_eq_of_le h₁ with h₁ | h₁
        · exact Or.inl (Or.inl h₁)
        rcases lt_or_eq_of_le h₂ with h₂ | h₂
        · exact Or.inl (Or.inr ⟨h₁, h₂⟩)
        · exact Or.inr (Prod.ext h₁ h₂)
      have hq' : q ≤ p := hq
      simp [he, hq']
    · simp [hq]
  have h := grskSweep_filter_prefix L hL p a ha hd w
  rw [hfilter] at h
  rw [show L = _ from grskRowMajor_through p, grskSweep, List.foldl_append] at h
  exact h

/-- Each immediate predecessor rectangle retains its corner diagonal up to
the next insertion. This applies to the north, west and northwest corners. -/
theorem grskBefore_eq_prefix {m n : ℕ} (w : GRSKRectangle m n)
    (p r a : Fin m × Fin n) (ha : grskDiagonal a = grskDiagonal p)
    (hp : grskLexLess p r) (h₁ : r.1.val ≤ p.1.val + 1) (h₂ : r.2.val ≤ p.2.val + 1) :
    grskBefore w r a = grskPrefix w p a := by
  let L := (grskRowMajor m n).filter (fun q ↦ decide (grskLexLess q r))
  have hL : L.Pairwise (fun q r ↦ ¬ r ≤ q) :=
    (pairwise_grskRowMajor m n).sublist (List.filter_sublist ..)
  have hd (q : Fin m × Fin n) (hq : q ∈ L) (hn : ¬ q ≤ p) : grskDiagonal q ≠ grskDiagonal p := by
    have he := of_decide_eq_true (List.mem_filter.mp hq).2
    change ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) at hn
    unfold grskLexLess at he
    unfold grskDiagonal
    omega
  have hfilter : L.filter (fun q ↦ decide (q ≤ p)) =
      (grskRowMajor m n).filter (fun q ↦ decide (q ≤ p)) := by
    unfold L
    rw [List.filter_filter]
    congr 1
    funext q
    by_cases hq : q ≤ p
    · have he : grskLexLess q r := by
        unfold grskLexLess at hp ⊢
        change q.1 ≤ p.1 ∧ q.2 ≤ p.2 at hq
        omega
      simp [he, hq]
    · simp [hq]
  have h := grskSweep_filter_prefix L hL p a ha hd w
  rw [hfilter] at h
  exact h

/-- Corner-diagonal shape of a rectangular prefix. -/
@[expose] noncomputable def grskPrefixProduct {m n : ℕ} (w : GRSKRectangle m n)
    (p : Fin m × Fin n) (k : ℕ) : ℝ :=
  grskDiagonalProduct (grskPrefix w p) p.1 p.2 k

theorem grskPrefixProduct_pos {m n : ℕ} (w : GRSKRectangle m n)
    (p : Fin m × Fin n) (k : ℕ) : 0 < grskPrefixProduct w p k := by
  unfold grskPrefixProduct grskDiagonalProduct
  exact Finset.prod_pos fun r _ ↦ ((grskPrefix w p) (grskDiagonalCell p.1 p.2 r)).property

private theorem grskDiagonalProduct_congr {m n : ℕ} (w v : GRSKRectangle m n)
    (i : Fin m) (j : Fin n) (k : ℕ)
    (h : ∀ r < k, w (grskDiagonalCell i j r) = v (grskDiagonalCell i j r)) :
    grskDiagonalProduct w i j k = grskDiagonalProduct v i j k :=
  Finset.prod_congr rfl (fun r hr ↦ congrArg Subtype.val (h r (Finset.mem_range.mp hr)))

theorem grskPrefixProduct_after {m n : ℕ} (w : GRSKRectangle m n)
    (p : Fin m × Fin n) {k : ℕ} (hk : k ≤ min p.1.val p.2.val + 1) :
    grskPrefixProduct w p k =
      grskDiagonalProduct (grskInsert p.1 p.2 (grskBefore w p)) p.1 p.2 k := by
  apply grskDiagonalProduct_congr
  intro r hr
  exact (grskInsert_before_eq_prefix w p _ (grskDiagonalCell_diagonal p.1 p.2 (by omega))).symm

theorem grskPrefixProduct_before {m n : ℕ} (w : GRSKRectangle m n)
    (p q : Fin m × Fin n) (hp : grskLexLess p q)
    (h₁ : q.1.val ≤ p.1.val + 1) (h₂ : q.2.val ≤ p.2.val + 1)
    {k : ℕ} (hk : k ≤ min p.1.val p.2.val + 1) :
    grskDiagonalProduct (grskBefore w q) p.1 p.2 k = grskPrefixProduct w p k := by
  apply grskDiagonalProduct_congr
  intro r hr
  exact grskBefore_eq_prefix w p q _ (grskDiagonalCell_diagonal p.1 p.2 (by omega)) hp h₁ h₂

private theorem grskDiagonalCell_north {m n : ℕ} (i : Fin m) (j : Fin n) (r : ℕ) :
    (previousIndex (grskDiagonalCell i j r).1, (grskDiagonalCell i j r).2) =
      grskDiagonalCell (previousIndex i) j r := by
  apply Prod.ext
  · apply Fin.ext
    change i.val - r - 1 = i.val - 1 - r
    omega
  · rfl

private theorem grskDiagonalCell_west {m n : ℕ} (i : Fin m) (j : Fin n) (r : ℕ) :
    ((grskDiagonalCell i j r).1, previousIndex (grskDiagonalCell i j r).2) =
      grskDiagonalCell i (previousIndex j) r := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change j.val - r - 1 = j.val - 1 - r
    omega

private theorem grskDiagonalCell_northwest {m n : ℕ} (i : Fin m) (j : Fin n) (r : ℕ) :
    grskDiagonalCell i j (r + 1) = grskDiagonalCell (previousIndex i) (previousIndex j) r := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [grskDiagonalCell, previousIndex] <;> omega

/-- Sweep recurrence in terms of the three predecessor shapes. Its single
incoming factor supplies the north and west moves and the common corner
case. -/
theorem grskPrefixProduct_insert_real {m n : ℕ} (w : GRSKRectangle m n)
    (i : Fin m) (j : Fin n) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    {k : ℕ} (hk : k ≤ min i.val j.val) :
    let u := grskBefore w (i, j)
    let s := grskDiagonalCell i j k
    grskPrefixProduct w (i, j) (k + 1) * grskPrefixProduct w (previousIndex i, previousIndex j) k =
      (w (i,j)).val * grskIncoming u s.1 s.2 *
        (grskPrefixProduct w (previousIndex i, j) k * grskPrefixProduct w (i, previousIndex j) k) := by
  let u := grskBefore w (i, j)
  let s := grskDiagonalCell i j k
  let A := grskDiagonalProduct u (previousIndex i) (previousIndex j) k
  let B := grskDiagonalProduct u (previousIndex i) j k
  let C := grskDiagonalProduct u i (previousIndex j) k
  have hpi : previousIndex i < i := show i.val - 1 < i.val by omega
  have hpj : previousIndex j < j := show j.val - 1 < j.val by omega
  have ha : A = grskPrefixProduct w (previousIndex i, previousIndex j) k := by
    apply grskPrefixProduct_before w (previousIndex i, previousIndex j) (i, j) (Or.inl hpi) <;>
      simp only [previousIndex] <;> omega
  have hb : B = grskPrefixProduct w (previousIndex i, j) k := by
    apply grskPrefixProduct_before w (previousIndex i, j) (i, j) (Or.inl hpi) <;>
      simp only [previousIndex] <;> omega
  have hc : C = grskPrefixProduct w (i, previousIndex j) k := by
    apply grskPrefixProduct_before w (i, previousIndex j) (i, j) (Or.inr ⟨rfl, hpj⟩) <;>
      simp only [previousIndex] <;> omega
  change grskPrefixProduct w (i,j) (k + 1) * grskPrefixProduct w _ k =
    (w (i,j)).val * grskIncoming u s.1 s.2 * (grskPrefixProduct w _ k * grskPrefixProduct w _ k)
  rw [grskPrefixProduct_after _ _ (Nat.succ_le_succ hk), ← ha, ← hb, ← hc,
    grskDiagonalProduct_insert u i j hk]
  change (u (i,j)).val * grskIncoming u s.1 s.2 * _ * A = _
  rw [show u (i,j) = w (i,j) from grskBefore_input w _, Finset.prod_div_distrib,
    Finset.prod_mul_distrib]
  simp_rw [grskDiagonalCell_north, grskDiagonalCell_west, grskDiagonalCell_northwest]
  change (w (i,j)).val * grskIncoming u s.1 s.2 * (B * C / A) * A = _
  have hA : A ≠ 0 := ha ▸ (grskPrefixProduct_pos w (previousIndex i, previousIndex j) k).ne'
  rw [mul_assoc, div_mul_cancel₀ _ hA]

end HalfSpaceKPZ.Polymer
