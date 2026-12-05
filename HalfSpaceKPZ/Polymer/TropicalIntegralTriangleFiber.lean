module

public import HalfSpaceKPZ.Polymer.GelfandTsetlinIntegralCount
public import HalfSpaceKPZ.Polymer.TropicalIntegralTriangleInsertion

/-! # Finite upper-row fibers and reversible one-letter insertion -/

noncomputable section
public section

open Finset

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

/-- Fix the coordinates outside each finite row so that the upper-row fibers
contain one representative of each integral array. -/
@[expose] def Padded : {n : ℕ} → IntegralTropicalTriangle n → Prop
  | 0, .empty => True
  | n+1, .addRow l row => l.Padded ∧ ∀ j ≥ n+1, row j = 0

theorem upper_eq_zero_of_ge {n : ℕ} {t : IntegralTropicalTriangle n}
    (ht : t.Padded) {j : ℕ} (hj : n ≤ j) : t.upper j = 0 := by
  cases t with
  | empty => rfl
  | addRow => exact ht.2 j hj

theorem insert_padded {n : ℕ} (t : IntegralTropicalTriangle n) (i : Fin n) (ht : t.Padded) :
    (t.insert i).1.Padded := by
  induction t with
  | empty => exact Fin.elim0 i
  | @addRow n l row ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change l.Padded ∧ ∀ k ≥ n+1, integralRowModify row 0 1 k = 0
      exact ⟨ht.1,fun k hk ↦ (integralRowModify_of_ne row (by omega) 1).trans (ht.2 k hk)⟩
    · let p := l.insert j
      let k := integralAdjacentRoute row l.upper (some p.2)
      change p.1.Padded ∧ ∀ a ≥ n+1, integralRowModify row k.val 1 a = 0
      exact ⟨ih j ht.1,fun a ha ↦
        (integralRowModify_of_ne row (by have := k.isLt; omega) 1).trans (ht.2 a ha)⟩

theorem remove_padded {n : ℕ} (t : IntegralTropicalTriangle n) (i : Fin n) (ht : t.Padded) :
    (t.remove i).1.Padded := by
  induction t with
  | empty => exact Fin.elim0 i
  | @addRow n l row ih =>
    have hRow : ∀ k ≥ n+1, integralRowModify row i.val (-1) k = 0 := fun k hk ↦
      (integralRowModify_of_ne row (by have := i.isLt; omega) (-1)).trans (ht.2 k hk)
    cases hj : integralAdjacentUnroute row l.upper i with
    | none =>
      simp only [remove,hj]
      exact ⟨ht.1,hRow⟩
    | some j =>
      simp only [remove,hj]
      exact ⟨ih j ht.1,hRow⟩

/-- Negation and a staircase shift turn a weakly decreasing row into
strictly increasing particles. -/
@[expose] def rowParticles (n : ℕ) (row : ℕ → ℤ) (i : Fin n) : ℤ :=
  (i.val:ℤ)-row i.val

/-- Decode the particle chart as a padded upper row. -/
@[expose] def particleRow {n : ℕ} (x : Fin n → ℤ) (j : ℕ) : ℤ :=
  if h : j < n then (j:ℤ)-x ⟨j,h⟩ else 0

@[simp] theorem rowParticles_particleRow {n : ℕ} (x : Fin n → ℤ) :
    rowParticles n (particleRow x) = x := by
  funext i
  simp [rowParticles,particleRow,i.isLt]

theorem upper_eq_particleRow {n : ℕ} {t : IntegralTropicalTriangle n}
    (ht : t.Padded) : particleRow (rowParticles n t.upper) = t.upper := by
  funext i
  by_cases hi : i < n
  · simp [rowParticles,particleRow,hi]
  · simp [particleRow,hi,upper_eq_zero_of_ge ht (by omega : n ≤ i)]

theorem strictMono_rowParticles {n : ℕ} {t : IntegralTropicalTriangle n} (ht : t.Interlaces) :
    StrictMono (rowParticles n t.upper) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := upper_weaklyDescending t ht i.val (by have := i.isLt; omega)
    simp only [rowParticles,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ]
    omega

theorem integralAdjacentInterlaces_iff_mem_row {n : ℕ} {r s : ℕ → ℤ} :
    integralAdjacentInterlaces n r s ↔
      rowParticles n s ∈ gelfandTsetlinIntegralRow (rowParticles (n+1) r) := by
  rw [mem_gelfandTsetlinIntegralRow]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    simp only [rowParticles,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]
    omega
  · intro h j hj
    have hi := h ⟨j,hj⟩
    simp only [rowParticles,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ] at hi
    omega

/-- Adjoin the chosen particle row to a smaller triangle. -/
@[expose] def addParticleRow {n : ℕ} (x : Fin (n+1) → ℤ) :
    IntegralTropicalTriangle n ↪ IntegralTropicalTriangle (n+1) where
  toFun t := t.addRow (particleRow x)
  inj' := by intro t u hu; cases hu; rfl

/-- Enumerate every padded interlacing triangle with the given top particles. -/
@[expose] def fiber : (n : ℕ) → (Fin n → ℤ) → Finset (IntegralTropicalTriangle n)
  | 0, _ => {.empty}
  | n+1, x => by
    classical
    exact (gelfandTsetlinIntegralRow x).biUnion (fun y ↦ (fiber n y).map (addParticleRow x))

theorem mem_fiber_iff {n : ℕ} {x : Fin n → ℤ} {t : IntegralTropicalTriangle n} :
    t ∈ fiber n x ↔ t.Padded ∧ t.Interlaces ∧ rowParticles n t.upper = x := by
  classical
  induction t with
  | empty =>
    simp only [fiber,Finset.mem_singleton]
    exact ⟨fun _ ↦ ⟨trivial,trivial,funext (fun i ↦ Fin.elim0 i)⟩,fun _ ↦ trivial⟩
  | @addRow n l row ih =>
    simp only [fiber,Finset.mem_biUnion,Finset.mem_map]
    constructor
    · rintro ⟨y,hy,t,ht,htEq⟩
      change t.addRow (particleRow x) = l.addRow row at htEq
      cases htEq
      obtain ⟨hPad,hInt,hPart⟩ := ih.mp ht
      refine ⟨⟨hPad,fun j hj ↦ by simp [particleRow,not_lt.mpr hj]⟩,⟨hInt,?_⟩,
        rowParticles_particleRow x⟩
      rw [integralAdjacentInterlaces_iff_mem_row,hPart,rowParticles_particleRow]
      exact hy
    · rintro ⟨hPad,hInt,hPart⟩
      change rowParticles (n+1) row = x at hPart
      have hr : particleRow x = row := by
        rw [← hPart]
        exact upper_eq_particleRow (t := l.addRow row) hPad
      refine ⟨rowParticles n l.upper,?_,l,ih.mpr ⟨hPad.1,hInt.1,rfl⟩,?_⟩
      · rw [← hPart,← integralAdjacentInterlaces_iff_mem_row]
        exact hInt.2
      · change l.addRow (particleRow x) = l.addRow row
        rw [hr]

/-- Distinct lower particle rows give disjoint subclasses of one fiber. -/
private theorem disjoint_fiber_maps {n : ℕ} (x : Fin (n+1) → ℤ) {y z : Fin n → ℤ}
    (hyz : y ≠ z) : Disjoint ((fiber n y).map (addParticleRow x))
      ((fiber n z).map (addParticleRow x)) := by
  apply Finset.disjoint_left.mpr
  intro t ht hu
  obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp ht
  obtain ⟨k,hk,heq⟩ := Finset.mem_map.mp hu
  have hkEq : k = l := (addParticleRow x).injective heq
  subst k
  exact hyz ((mem_fiber_iff.mp hl).2.2.symm.trans (mem_fiber_iff.mp hk).2.2)

theorem card_fiber {n : ℕ} {x : Fin (n+1) → ℤ} :
    (fiber (n+1) x).card = gelfandTsetlinIntegralFiberCount n x := by
  classical
  induction n with
  | zero =>
    have hr : gelfandTsetlinIntegralRow x = {fun i ↦ Fin.elim0 i} := by
      ext y
      rw [mem_gelfandTsetlinIntegralRow,Finset.mem_singleton]
      exact ⟨fun _ ↦ funext (fun i ↦ Fin.elim0 i), fun _ i ↦ Fin.elim0 i⟩
    simp [fiber,hr,gelfandTsetlinIntegralFiberCount]
  | succ n ih =>
    rw [fiber,Finset.card_biUnion]
    · simp only [Finset.card_map,ih,gelfandTsetlinIntegralFiberCount]
    · exact fun y _ z _ hyz ↦ disjoint_fiber_maps x hyz

theorem card_fiber_eq_vandermonde {n : ℕ} {x : Fin (n+1) → ℤ} (hx : StrictMono x) :
    ((fiber (n+1) x).card:ℝ) = (Matrix.vandermonde (fun i ↦ (x i:ℝ))).det /
        (∏ j ∈ Finset.range (n+1), (j.factorial:ℝ)) := by
  rw [card_fiber,gelfandTsetlinIntegralFiberCount_eq_vandermonde hx]

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle
