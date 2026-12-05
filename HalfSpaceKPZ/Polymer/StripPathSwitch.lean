module

public import HalfSpaceKPZ.Polymer.PolymerStripTransfer
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! # The weight-preserving switching operation for intersecting strip paths -/

public section

namespace HalfSpaceKPZ.Polymer

private theorem rowTransfer_split {n : ℕ} (w : Fin n → ℝ) {a b c : Fin n}
    (hac : a ≤ c) (hcb : c ≤ b) :
    stripRowTransfer w a b = (∏ x ∈ Finset.Icc a c, w x) * ∏ x ∈ Finset.Ioc c b, w x := by
  have hsets : Finset.Icc a c ∪ Finset.Ioc c b = Finset.Icc a b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨ha, hc⟩ | ⟨hc, hb⟩)
      · exact ⟨ha, hc.trans hcb⟩
      · exact ⟨hac.trans hc.le, hb⟩
    · rintro ⟨ha, hb⟩
      exact if hx : x ≤ c then Or.inl ⟨ha, hx⟩ else Or.inr ⟨lt_of_not_ge hx, hb⟩
  have hd : Disjoint (Finset.Icc a c) (Finset.Ioc c b) := Finset.disjoint_left.mpr fun x h₁ h₂ ↦
    (not_lt_of_ge (Finset.mem_Icc.mp h₁).2) (Finset.mem_Ioc.mp h₂).1
  rw [stripRowTransfer, ite_eq_left (hac.trans hcb), ← hsets, Finset.prod_union hd]

/-- At a shared vertex of a row, exchanging the two incoming segments
preserves the product of the inclusive interval weights. -/
theorem stripRowTransfer_switch_weight {n : ℕ} (w : Fin n → ℝ) {a b a' b' c : Fin n}
    (ha : a ≤ c) (hb : c ≤ b) (ha' : a' ≤ c) (hb' : c ≤ b') :
    stripRowTransfer w a b * stripRowTransfer w a' b' =
      stripRowTransfer w a' b * stripRowTransfer w a b' := by
  rw [rowTransfer_split w ha hb, rowTransfer_split w ha' hb', rowTransfer_split w ha' hb,
    rowTransfer_split w ha hb']
  ring

/-- Exchange the two prefixes up to the given row, keeping the exits from
that row and all later row coordinates. -/
@[expose] def switchStripPrefixes {k n m : ℕ} (row : Fin m) (i j : Fin k)
    (P : Fin k → StripPath n m) : Fin k → StripPath n m :=
  fun l r ↦ if r ≤ row.castSucc then P (Equiv.swap i j l) r else P l r

theorem switchStripPrefixes_involutive {k n m : ℕ} (row : Fin m) (i j : Fin k) :
    Function.Involutive (switchStripPrefixes (n := n) row i j) := by
  intro P
  funext l r
  by_cases h : r ≤ row.castSucc <;> simp [switchStripPrefixes, h, Equiv.swap_apply_self]

theorem switchStripPrefixes_start {k n m : ℕ} (row : Fin m) (i j : Fin k) (P : Fin k → StripPath n m)
    (l : Fin k) : switchStripPrefixes row i j P l 0 = P (Equiv.swap i j l) 0 := by
  rw [switchStripPrefixes, ite_eq_left (Fin.zero_le _)]

theorem switchStripPrefixes_finish {k n m : ℕ} (row : Fin m) (i j : Fin k) (P : Fin k → StripPath n m)
    (l : Fin k) : switchStripPrefixes row i j P l (Fin.last m) = P l (Fin.last m) := by
  rw [switchStripPrefixes, ite_eq_right (not_le.mpr (Fin.castSucc_lt_last _))]

private theorem prod_congr_switch_pair {k : ℕ} {f g : Fin k → ℝ} {i j : Fin k}
    (hij : i ≠ j) (hpair : f i * f j = g i * g j)
    (h : ∀ l, l ≠ i → l ≠ j → f l = g l) :
    (∏ l, f l) = ∏ l, g l := by
  let S : Finset (Fin k) := {i, j}
  have hsubset : S ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_sdiff (f := f) hsubset, ← Finset.prod_sdiff (f := g) hsubset]
  congr 1
  · exact Finset.prod_congr rfl fun l hl ↦ h l
      (fun e ↦ (Finset.mem_sdiff.mp hl).2 (by simp [S, e]))
      (fun e ↦ (Finset.mem_sdiff.mp hl).2 (by simp [S, e]))
  · simpa only [S, Finset.prod_pair hij] using hpair

/-- For an intersecting pair, switching the prefixes preserves the weight of
the full tuple of paths, without any assumption on the signs of the weights. -/
theorem prod_stripPathWeight_switchStripPrefixes {k n : ℕ} (rows : List (Fin n → ℝ))
    {P : Fin k → StripPath n rows.length} {i j : Fin k} (hij : i ≠ j)
    {r : Fin rows.length} {c : Fin n}
    (hi : c ∈ Finset.Icc (P i r.castSucc) (P i r.succ))
    (hj : c ∈ Finset.Icc (P j r.castSucc) (P j r.succ)) :
    (∏ l, stripPathWeight rows (switchStripPrefixes r i j P l)) =
      ∏ l, stripPathWeight rows (P l) := by
  simp only [stripPathWeight]
  simp only [Finset.prod_comm (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Fin rows.length)))]
  apply Finset.prod_congr rfl
  intro s _
  rcases lt_trichotomy s r with hs | hs | hs
  · have h₁ : s.castSucc ≤ r.castSucc := Fin.castSucc_le_castSucc_iff.2 hs.le
    have h₂ : s.succ ≤ r.castSucc := by exact Fin.succ_le_castSucc_iff.2 hs
    simp only [switchStripPrefixes, ite_eq_left h₁, ite_eq_left h₂]
    exact Equiv.prod_comp (Equiv.swap i j)
      (fun l ↦ stripRowTransfer rows[s] (P l s.castSucc) (P l s.succ))
  · subst s
    have h₁ : r.castSucc ≤ r.castSucc := le_rfl
    have h₂ : ¬ r.succ ≤ r.castSucc := not_le.mpr Fin.castSucc_lt_succ
    simp only [switchStripPrefixes, ite_eq_left h₁, ite_eq_right h₂]
    apply prod_congr_switch_pair hij
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (stripRowTransfer_switch_weight rows[r] (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).symm
    · exact fun _ h₁ h₂ ↦ by rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · have h₁ : ¬ s.castSucc ≤ r.castSucc := not_le.mpr (Fin.castSucc_lt_castSucc_iff.2 hs)
    have h₂ : ¬ s.succ ≤ r.castSucc := by
      exact not_le.mpr ((Fin.castSucc_lt_castSucc_iff.2 hs).trans Fin.castSucc_lt_succ)
    simp only [switchStripPrefixes, ite_eq_right h₁, ite_eq_right h₂]

/-- Lexicographic order first compares the row, then the column, then the path
labels. Choosing its maximum makes the switching rule stable. -/
abbrev StripCollisionKey (k n m : ℕ) := (Fin m ×ₗ Fin n) ×ₗ (Fin k ×ₗ Fin k)

namespace StripCollisionKey

def row {k n m : ℕ} (γ : StripCollisionKey k n m) : Fin m := (ofLex (ofLex γ).1).1
def column {k n m : ℕ} (γ : StripCollisionKey k n m) : Fin n := (ofLex (ofLex γ).1).2
def first {k n m : ℕ} (γ : StripCollisionKey k n m) : Fin k := (ofLex (ofLex γ).2).1
def second {k n m : ℕ} (γ : StripCollisionKey k n m) : Fin k := (ofLex (ofLex γ).2).2

end StripCollisionKey

/-- All intersections, including the labels of both intersecting paths. -/
def stripCollisions {k n m : ℕ} (P : Fin k → StripPath n m) : Finset (StripCollisionKey k n m) :=
  Finset.univ.filter fun γ ↦ γ.first < γ.second ∧
    γ.column ∈ Finset.Icc (P γ.first γ.row.castSucc) (P γ.first γ.row.succ) ∧
    γ.column ∈ Finset.Icc (P γ.second γ.row.castSucc) (P γ.second γ.row.succ)

theorem mem_stripCollisions {k n m : ℕ} {P : Fin k → StripPath n m} {γ : StripCollisionKey k n m} :
    γ ∈ stripCollisions P ↔ γ.first < γ.second ∧
      γ.column ∈ Finset.Icc (P γ.first γ.row.castSucc) (P γ.first γ.row.succ) ∧
      γ.column ∈ Finset.Icc (P γ.second γ.row.castSucc) (P γ.second γ.row.succ) := by
  simp [stripCollisions]

theorem stripCollisions_eq_empty_iff {k n m : ℕ} (P : Fin k → StripPath n m) :
    stripCollisions P = ∅ ↔ stripPathFamilyDisjoint P := by
  classical
  constructor
  · intro h
    unfold stripPathFamilyDisjoint
    intro i j hij r
    apply Finset.disjoint_left.2
    intro c hi hj
    have hf (i j : Fin k) (hij : i < j) (hi : c ∈ Finset.Icc (P i r.castSucc) (P i r.succ))
        (hj : c ∈ Finset.Icc (P j r.castSucc) (P j r.succ)) : False := by
      let γ : StripCollisionKey k n m := toLex (toLex (r, c), toLex (i, j))
      have hγ : γ ∈ stripCollisions P := mem_stripCollisions.2 ⟨hij, hi, hj⟩
      rw [h] at hγ
      exact Finset.notMem_empty _ hγ
    rcases lt_or_gt_of_ne hij with h | h
    · exact hf i j h hi hj
    · exact hf j i h hj hi
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.2
    intro γ hγ
    obtain ⟨hi, h₁, h₂⟩ := mem_stripCollisions.1 hγ
    exact Finset.disjoint_left.1 (h _ _ hi.ne _) h₁ h₂

private theorem switchStripPrefixes_row_membership {k n m : ℕ}
    {P : Fin k → StripPath n m} {r : Fin m} {i j l : Fin k} {c : Fin n}
    (hi : P i r.castSucc ≤ c) (hj : P j r.castSucc ≤ c) {s : Fin m} {d : Fin n}
    (h : r < s ∨ r = s ∧ c ≤ d) :
    d ∈ Finset.Icc (switchStripPrefixes r i j P l s.castSucc) (switchStripPrefixes r i j P l s.succ) ↔
      d ∈ Finset.Icc (P l s.castSucc) (P l s.succ) := by
  rcases h with hs | ⟨hs, hcd⟩
  · have h₁ : ¬ s.castSucc ≤ r.castSucc := not_le.mpr (Fin.castSucc_lt_castSucc_iff.2 hs)
    have h₂ : ¬ s.succ ≤ r.castSucc := by
      exact not_le.mpr ((Fin.castSucc_lt_castSucc_iff.2 hs).trans Fin.castSucc_lt_succ)
    simp only [switchStripPrefixes, ite_eq_right h₁, ite_eq_right h₂]
  · subst s
    have h₂ : ¬ r.succ ≤ r.castSucc := not_le.mpr Fin.castSucc_lt_succ
    simp only [switchStripPrefixes, le_refl, ite_true, ite_eq_right h₂, Finset.mem_Icc]
    by_cases hl : l = i
    · subst l
      simp [Equiv.swap_apply_left, hj.trans hcd, hi.trans hcd]
    · by_cases hl' : l = j
      · subst l
        simp [Equiv.swap_apply_right, hi.trans hcd, hj.trans hcd]
      · simp only [Equiv.swap_apply_of_ne_of_ne hl hl']

/-- Switching at an intersection leaves every collision at that vertex
or a later vertex unchanged, including the labels of the paths involved. -/
theorem mem_stripCollisions_switch_iff_of_le {k n m : ℕ}
    {P : Fin k → StripPath n m} {γ δ : StripCollisionKey k n m}
    (hγ : γ ∈ stripCollisions P) (hle : γ ≤ δ) :
    δ ∈ stripCollisions (switchStripPrefixes γ.row γ.first γ.second P) ↔
      δ ∈ stripCollisions P := by
  obtain ⟨_, h₁, h₂⟩ := mem_stripCollisions.1 hγ
  have htime : γ.row < δ.row ∨ γ.row = δ.row ∧ γ.column ≤ δ.column := by
    have h := Prod.Lex.monotone_fst _ _ hle
    exact Prod.Lex.le_iff.1 h
  simp only [mem_stripCollisions,
    switchStripPrefixes_row_membership (Finset.mem_Icc.1 h₁).1 (Finset.mem_Icc.1 h₂).1 htime]

/-- The maximum collision is unchanged by switching at that collision.
This is the deterministic involution used to cancel the intersecting terms
in the determinant expansion. -/
theorem max_stripCollisions_switch {k n m : ℕ} (P : Fin k → StripPath n m)
    (h : (stripCollisions P).Nonempty) :
    let γ := (stripCollisions P).max' h
    let Q := switchStripPrefixes γ.row γ.first γ.second P
    ∃ hQ : (stripCollisions Q).Nonempty, (stripCollisions Q).max' hQ = γ := by
  intro γ Q
  have hγ : γ ∈ stripCollisions P := Finset.max'_mem _ _
  have hγQ : γ ∈ stripCollisions Q :=
    (mem_stripCollisions_switch_iff_of_le hγ le_rfl).2 hγ
  let hQ : (stripCollisions Q).Nonempty := ⟨γ, hγQ⟩
  refine ⟨hQ, le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ _ hγQ)⟩
  intro δ hδ
  by_contra! hlt
  have hd := (mem_stripCollisions_switch_iff_of_le (δ := δ) hγ hlt.le).1 hδ
  exact (not_lt_of_ge (Finset.le_max' _ _ hd)) hlt

end HalfSpaceKPZ.Polymer
