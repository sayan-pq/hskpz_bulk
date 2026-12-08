import SixVertexJams.TropicalRSKGrid

/-!
# The cells used by a growth plan are distinct

The region below a space-like boundary contains one more cell after a
corner growth step. Consequently its inputs are distinct coordinates of the
original geometric random field.
-/

namespace SixVertexJams.GeometricLPP

/-- Membership in the lattice region below the indicated boundary. -/
def BoundaryContainsCell : List Bool → (ℕ × ℕ) → (ℕ × ℕ) → Prop
  | [], _, _ => False
  | true :: rest, p, c =>
      (c.1 = p.1 ∧ c.2 < p.2) ∨ BoundaryContainsCell rest (boundaryStep true p) c
  | false :: rest, p, c => BoundaryContainsCell rest (boundaryStep false p) c

theorem BoundaryContainsCell.left_le {word : List Bool} {p c : ℕ × ℕ}
    (h : BoundaryContainsCell word p c) : p.1 ≤ c.1 := by
  induction word generalizing p with
  | nil => exact h.elim
  | cons b word ih =>
    cases b
    · exact ih (p := boundaryStep false p) h
    · rcases h with h | h
      · exact h.1.ge
      · exact Nat.le_of_succ_le (ih h)

theorem boundaryPosition_left_le (word : List Bool) (p : ℕ × ℕ) :
    p.1 ≤ (boundaryPosition word p).1 := by
  induction word generalizing p with
  | nil => exact le_rfl
  | cons b word ih =>
    have h : p.1 ≤ (boundaryStep b p).1 := by cases b <;> simp [boundaryStep]
    exact h.trans (ih (boundaryStep b p))

theorem boundaryContainsCell_grow_iff {prior suffix : List Bool} {p c : ℕ × ℕ}
    (hy : (prior ++ false :: true :: suffix).count false ≤ p.2) :
    BoundaryContainsCell (prior ++ true :: false :: suffix) p c ↔
      BoundaryContainsCell (prior ++ false :: true :: suffix) p c ∨
        c = boundaryCornerCell prior p := by
  induction prior generalizing p with
  | nil =>
    obtain ⟨x,y⟩ := p
    obtain ⟨u,v⟩ := c
    have hy' : 0 < y := by simp at hy; omega
    change ((u = x ∧ v < y) ∨ BoundaryContainsCell suffix (x + 1, y - 1) (u,v)) ↔
      ((u = x ∧ v < y - 1) ∨ BoundaryContainsCell suffix (x + 1, y - 1) (u,v)) ∨
        (u,v) = (x,y-1)
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨h₁,h₂⟩ | h)
      · by_cases h₃ : v < y - 1
        · exact Or.inl (Or.inl ⟨h₁,h₃⟩)
        · exact Or.inr ⟨h₁, by omega⟩
      · exact Or.inl (Or.inr h)
    · rintro ((⟨h₁,h₂⟩ | h) | ⟨h₁,h₂⟩)
      · exact Or.inl ⟨h₁, by omega⟩
      · exact Or.inr h
      · exact Or.inl ⟨h₁, by omega⟩
  | cons b prior ih =>
    have hbound : (prior ++ false :: true :: suffix).count false ≤ (boundaryStep b p).2 := by
      cases b <;> simp [boundaryStep] at hy ⊢ <;> omega
    cases b
    · exact ih hbound
    · change ((c.1 = p.1 ∧ c.2 < p.2) ∨
          BoundaryContainsCell (prior ++ true :: false :: suffix) (boundaryStep true p) c) ↔
        ((c.1 = p.1 ∧ c.2 < p.2) ∨
          BoundaryContainsCell (prior ++ false :: true :: suffix) (boundaryStep true p) c) ∨
          c = boundaryCornerCell prior (boundaryStep true p)
      rw [ih hbound, or_assoc]

theorem boundaryCornerCell_not_contains {prior suffix : List Bool} {p : ℕ × ℕ}
    (hy : (prior ++ false :: true :: suffix).count false ≤ p.2) :
    ¬ BoundaryContainsCell (prior ++ false :: true :: suffix) p (boundaryCornerCell prior p) := by
  induction prior generalizing p with
  | nil =>
    obtain ⟨x,y⟩ := p
    intro h
    change ((x = x ∧ y - 1 < y - 1) ∨ BoundaryContainsCell suffix (x + 1, y - 1) (x,y-1)) at h
    rcases h with ⟨_,h⟩ | h
    · exact (lt_irrefl _ h).elim
    · have hh := h.left_le
      omega
  | cons b prior ih =>
    have hbound : (prior ++ false :: true :: suffix).count false ≤ (boundaryStep b p).2 := by
      cases b <;> simp [boundaryStep] at hy ⊢ <;> omega
    cases b
    · exact ih hbound
    · let c := boundaryCornerCell prior (boundaryStep true p)
      change ¬ ((c.1 = p.1 ∧ c.2 < p.2) ∨
        BoundaryContainsCell (prior ++ false :: true :: suffix) (boundaryStep true p) c)
      rintro (⟨h, _⟩ | h)
      · have hc := boundaryPosition_left_le prior (boundaryStep true p)
        change p.1 + 1 ≤ c.1 at hc
        omega
      · exact ih hbound h

theorem boundaryGrowthCells_injective {start finish : List Bool} {k : ℕ}
    (plan : BoundaryGrowth start finish k) {p : ℕ × ℕ} (hy : start.count false ≤ p.2) :
    Function.Injective (boundaryGrowthCells plan p) ∧
      ∀ i, BoundaryContainsCell finish p (boundaryGrowthCells plan p i) := by
  induction plan with
  | empty => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | @addCell k prior suffix earlier ih =>
    have hbound : (prior ++ false :: true :: suffix).count false ≤ p.2 :=
      earlier.count_false_eq.symm ▸ hy
    have hNew := boundaryCornerCell_not_contains hbound
    refine ⟨?_, ?_⟩
    · intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp only [boundaryGrowthCells, Fin.snoc_last, Fin.snoc_castSucc, Fin.ext_iff]
      · simp
      · intro h
        exact (hNew (h ▸ ih.2 _)).elim
      · intro h
        exact (hNew (h.symm ▸ ih.2 _)).elim
      · intro h
        exact congrArg (fun x : Fin k => x.val) (ih.1 h)
    · intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [boundaryGrowthCells, Fin.snoc_last]
        exact (boundaryContainsCell_grow_iff hbound).mpr (Or.inr rfl)
      | cast j =>
        simp only [boundaryGrowthCells, Fin.snoc_castSucc]
        exact (boundaryContainsCell_grow_iff hbound).mpr (Or.inl (ih.2 j))

end SixVertexJams.GeometricLPP
