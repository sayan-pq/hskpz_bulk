import SixVertexJams.GeometricLPPGrid
import Mathlib.Algebra.Order.Group.Finset

/-!
# The entrance decomposition of last passage with boundary weights

Each path enters the interior from one of the two axes. A bottom entrance
at `(a+1,1)` contributes the accumulated bottom value at `a+1` and the
homogeneous last-passage value from that entrance. The left entrances
have the transposed description.
-/

namespace SixVertexJams.GeometricLPP

open Finset

/-- Homogeneous last passage from the inclusive origin to `(i,j)`. -/
def interiorHeight (w : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => w 0 0
  | i + 1, 0 => interiorHeight w i 0 + w (i + 1) 0
  | 0, j + 1 => interiorHeight w 0 j + w 0 (j + 1)
  | i + 1, j + 1 => max (interiorHeight w (i + 1) j) (interiorHeight w i (j + 1)) + w (i + 1) (j + 1)
termination_by i j => i + j

/-- Grid recurrence permitting unreachable states. The profiles are
indexed by the coordinate minus one, and the origin cannot enter the bulk. -/
def entranceHeight (h v : ℕ → WithBot ℕ) (w : ℕ → ℕ → ℕ) : ℕ → ℕ → WithBot ℕ
  | 0, 0 => ⊥
  | 0, j + 1 => v j
  | i + 1, 0 => h i
  | i + 1, j + 1 => max (entranceHeight h v w (i + 1) j)
      (entranceHeight h v w i (j + 1)) + (w i j : WithBot ℕ)
termination_by i j => i + j

@[simp] theorem entranceHeight_bottom (h v : ℕ → WithBot ℕ) (w : ℕ → ℕ → ℕ) (i : ℕ) :
    entranceHeight h v w (i + 1) 0 = h i := by rw [entranceHeight]

@[simp] theorem entranceHeight_left (h v : ℕ → WithBot ℕ) (w : ℕ → ℕ → ℕ) (j : ℕ) :
    entranceHeight h v w 0 (j + 1) = v j := by rw [entranceHeight]

@[simp] theorem entranceHeight_bulk (h v : ℕ → WithBot ℕ) (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    entranceHeight h v w (i + 1) (j + 1) = max (entranceHeight h v w (i + 1) j)
      (entranceHeight h v w i (j + 1)) + (w i j : WithBot ℕ) := by rw [entranceHeight]

theorem entranceHeight_coe (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (i j : ℕ) (hij : 0 < i + j) :
    entranceHeight (fun a => (h (a + 1) : WithBot ℕ)) (fun b => (v (b + 1) : WithBot ℕ)) w i j =
      (gridHeight h v w i j : WithBot ℕ) := by
  match i, j with
  | 0, 0 => omega
  | 0, j + 1 =>
    rw [entranceHeight_left, gridHeight_left]
  | i + 1, 0 =>
    rw [entranceHeight_bottom, gridHeight]
  | i + 1, j + 1 =>
    rw [entranceHeight_bulk, gridHeight_bulk,
      entranceHeight_coe h v w (i + 1) j (by omega),
      entranceHeight_coe h v w i (j + 1) (by omega)]
    rfl
termination_by i + j

theorem entranceHeight_local {h v h' v' : ℕ → WithBot ℕ} (w : ℕ → ℕ → ℕ)
    (i j : ℕ) (hh : ∀ k < i, h k = h' k) (hv : ∀ k < j, v k = v' k) :
    entranceHeight h v w i j = entranceHeight h' v' w i j := by
  match i, j with
  | 0, 0 => rw [entranceHeight, entranceHeight]
  | 0, j + 1 =>
    simpa only [entranceHeight_left] using hv j (by omega)
  | i + 1, 0 =>
    simpa only [entranceHeight_bottom] using hh i (by omega)
  | i + 1, j + 1 =>
    rw [entranceHeight_bulk, entranceHeight_bulk,
      entranceHeight_local w (i + 1) j hh (fun _ hk => hv _ (by omega)),
      entranceHeight_local w i (j + 1) (fun _ hk => hh _ (by omega)) hv]
termination_by i + j

private theorem sup_withBot_add {α : Type*} (s : Finset α) (f : α → WithBot ℕ) (a : WithBot ℕ) :
    (s.sup f) + a = s.sup (fun t => f t + a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sup_insert]
    rcases le_total (f k) (s.sup f) with h | h
    · rw [max_eq_right h, max_eq_right ((add_le_add_right h a).trans_eq ih), ih]
    · rw [max_eq_left h, max_eq_left (ih.symm.trans_le (add_le_add_right h a))]

/-- Max-plus linearity for arbitrary finite collections of entrance profiles. -/
theorem entranceHeight_sup {α : Type*} (s : Finset α) (h v : α → ℕ → WithBot ℕ)
    (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    entranceHeight (fun a => s.sup fun k => h k a) (fun b => s.sup fun k => v k b) w i j =
      s.sup fun k => entranceHeight (h k) (v k) w i j := by
  match i, j with
  | 0, 0 => simp [entranceHeight]
  | 0, j + 1 =>
    simp only [entranceHeight_left]
  | i + 1, 0 =>
    simp only [entranceHeight_bottom]
  | i + 1, j + 1 =>
    simp only [entranceHeight_bulk, entranceHeight_sup s h v w (i + 1) j,
      entranceHeight_sup s h v w i (j + 1)]
    change (s.sup _ ⊔ s.sup _) + _ = s.sup _
    rw [← Finset.sup_sup, sup_withBot_add]
    rfl
termination_by i + j

private theorem entranceHeight_transpose (h v : ℕ → WithBot ℕ) (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    entranceHeight h v w i j = entranceHeight v h (fun a b => w b a) j i := by
  match i, j with
  | 0, 0 => simp [entranceHeight]
  | 0, j + 1 =>
    simp
  | i + 1, 0 =>
    simp
  | i + 1, j + 1 =>
    rw [entranceHeight_bulk, entranceHeight_bulk, entranceHeight_transpose h v w (i + 1) j,
      entranceHeight_transpose h v w i (j + 1), max_comm]
termination_by i + j

/-- The only accessible bottom height is at the specified entrance. -/
def seedHeight (a H : ℕ) (s : ℕ) : WithBot ℕ := if s = a then (H : WithBot ℕ) else ⊥

private theorem entranceHeight_bottomSeed_empty (w : ℕ → ℕ → ℕ) (a H i j : ℕ) (h : i ≤ a) :
    entranceHeight (seedHeight a H) (fun _ => ⊥) w i j = ⊥ := by
  match i, j with
  | 0, 0 => rw [entranceHeight]
  | 0, j + 1 =>
    rw [entranceHeight_left]
  | i + 1, 0 =>
    rw [entranceHeight_bottom, seedHeight, if_neg (by omega)]
  | i + 1, j + 1 =>
    rw [entranceHeight_bulk, entranceHeight_bottomSeed_empty w a H (i + 1) j h,
      entranceHeight_bottomSeed_empty w a H i (j + 1) (by omega)]
    simp
termination_by i + j

/-- The value of a single bottom entrance is its height plus the
homogeneous value in the rectangle northeast of that entrance. -/
theorem entranceHeight_bottomSeed (w : ℕ → ℕ → ℕ) (a H i j : ℕ) :
    entranceHeight (seedHeight a H) (fun _ => ⊥) w (a + i + 1) (j + 1) =
      ((H + interiorHeight (fun s t => w (a + s) t) i j : ℕ) : WithBot ℕ) := by
  match i, j with
  | 0, 0 =>
    rw [Nat.add_zero, entranceHeight_bulk, entranceHeight_bottom,
      entranceHeight_bottomSeed_empty w a H a 1 le_rfl, seedHeight, if_pos rfl, interiorHeight]
    simp
  | 0, j + 1 =>
    rw [Nat.add_zero, entranceHeight_bulk,
      entranceHeight_bottomSeed_empty w a H a (j + 2) le_rfl]
    change max (entranceHeight (seedHeight a H) (fun _ => ⊥) w (a + 1) (j + 1)) ⊥ + _ = _
    rw [max_bot_right, show a + 1 = a + 0 + 1 by omega,
      entranceHeight_bottomSeed w a H 0 j, interiorHeight]
    simp only [Nat.add_zero]
    norm_cast
    omega
  | i + 1, 0 =>
    rw [entranceHeight_bulk, entranceHeight_bottom, seedHeight, if_neg (by omega), max_bot_left]
    change entranceHeight (seedHeight a H) (fun _ => ⊥) w (a + i + 1) (0 + 1) + _ = _
    rw [entranceHeight_bottomSeed w a H i 0, interiorHeight]
    norm_cast
    omega
  | i + 1, j + 1 =>
    rw [entranceHeight_bulk, entranceHeight_bottomSeed w a H (i + 1) j]
    change max _ (entranceHeight (seedHeight a H) (fun _ => ⊥) w (a + i + 1) (j + 1 + 1)) + _ = _
    rw [entranceHeight_bottomSeed w a H i (j + 1), interiorHeight]
    let A := interiorHeight (fun s t => w (a + s) t) (i + 1) j
    let B := interiorHeight (fun s t => w (a + s) t) i (j + 1)
    let C := w (a + (i + 1)) (j + 1)
    change ((max (H + A) (H + B) + C : ℕ) : WithBot ℕ) = ((H + (max A B + C) : ℕ) : WithBot ℕ)
    exact congrArg (fun z : ℕ => (z : WithBot ℕ)) (by rw [Nat.add_max_add_left, Nat.add_assoc])
termination_by i + j

theorem entranceHeight_leftSeed (w : ℕ → ℕ → ℕ) (a H i j : ℕ) :
    entranceHeight (fun _ => ⊥) (seedHeight a H) w (i + 1) (a + j + 1) =
      ((H + interiorHeight (fun s t => w t (a + s)) j i : ℕ) : WithBot ℕ) := by
  rw [entranceHeight_transpose, entranceHeight_bottomSeed]

/-- Boundary entrances to the positive rectangle, indexed by their axis. -/
abbrev AxisEntrance (m n : ℕ) := Fin (m + 1) ⊕ Fin (n + 1)

def entranceScore (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (m n : ℕ) :
    AxisEntrance m n → ℕ
  | .inl a => h (a.val + 1) + interiorHeight (fun i j => w (a.val + i) j) (m - a.val) n
  | .inr a => v (a.val + 1) + interiorHeight (fun i j => w j (a.val + i)) (n - a.val) m

/-- The full passage height is the maximum of the two families of
boundary entrance scores. -/
theorem gridHeight_eq_sup_entranceScore (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (m n : ℕ) :
    gridHeight h v w (m + 1) (n + 1) =
      (Finset.univ : Finset (AxisEntrance m n)).sup (entranceScore h v w m n) := by
  classical
  let A : Finset (AxisEntrance m n) := Finset.univ
  let H : AxisEntrance m n → ℕ → WithBot ℕ :=
    Sum.elim (fun a => seedHeight a.val (h (a.val + 1))) (fun _ _ => ⊥)
  let V : AxisEntrance m n → ℕ → WithBot ℕ :=
    Sum.elim (fun _ _ => ⊥) (fun a => seedHeight a.val (v (a.val + 1)))
  have hH (k : ℕ) (hk : k < m + 1) :
      (↑(h (k + 1)) : WithBot ℕ) = A.sup (fun a => H a k) := by
    apply le_antisymm
    · have e : H (Sum.inl ⟨k,hk⟩) k = ↑(h (k + 1)) := by simp [H, seedHeight]
      rw [← e]
      exact Finset.le_sup (f := fun a => H a k) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro a _
      cases a with
      | inl a => by_cases e : k = a.val <;> simp [H, seedHeight, e]
      | inr a => simp [H]
  have hV (k : ℕ) (hk : k < n + 1) :
      (↑(v (k + 1)) : WithBot ℕ) = A.sup (fun a => V a k) := by
    apply le_antisymm
    · have e : V (Sum.inr ⟨k,hk⟩) k = ↑(v (k + 1)) := by simp [V, seedHeight]
      rw [← e]
      exact Finset.le_sup (f := fun a => V a k) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro a _
      cases a with
      | inl a => simp [V]
      | inr a => by_cases e : k = a.val <;> simp [V, seedHeight, e]
  have hS (a : AxisEntrance m n) :
      entranceHeight (H a) (V a) w (m + 1) (n + 1) =
        (↑(entranceScore h v w m n a) : WithBot ℕ) := by
    cases a with
    | inl a =>
      change entranceHeight (seedHeight a.val (h (a.val + 1))) (fun _ => ⊥) w (m + 1) (n + 1) = _
      have hm : a.val + (m - a.val) = m := Nat.add_sub_of_le (by omega)
      simpa only [hm, entranceScore] using entranceHeight_bottomSeed w a.val (h (a.val + 1)) (m - a.val) n
    | inr a =>
      change entranceHeight (fun _ => ⊥) (seedHeight a.val (v (a.val + 1))) w (m + 1) (n + 1) = _
      have hn : a.val + (n - a.val) = n := Nat.add_sub_of_le (by omega)
      simpa only [hn, entranceScore] using entranceHeight_leftSeed w a.val (v (a.val + 1)) m (n - a.val)
  have hA : A.Nonempty := ⟨Sum.inl 0, Finset.mem_univ _⟩
  apply WithBot.coe_inj.mp
  change (↑(gridHeight h v w (m + 1) (n + 1)) : WithBot ℕ) = ↑(A.sup (entranceScore h v w m n))
  rw [← entranceHeight_coe h v w _ _ (by omega), entranceHeight_local w _ _ hH hV,
    entranceHeight_sup]
  calc
    _ = A.sup (((↑) : ℕ → WithBot ℕ) ∘ entranceScore h v w m n) :=
      congrArg A.sup (funext hS)
    _ = _ := (Finset.coe_sup_of_nonempty hA (entranceScore h v w m n)).symm

/-- The max formula for the random rectangle already used by the finite
Burke and Rains identities. -/
theorem lastPassage_eq_sup_entranceScore (m n : ℕ) (x : Rectangle (m + 1) (n + 1)) :
    lastPassage (m + 1) (n + 1) x =
      (Finset.univ : Finset (AxisEntrance m n)).sup
        (entranceScore (gridBoundary x.1) (gridBoundary x.2.1) (gridWeight x.2.2) m n) := by
  rw [lastPassage_eq_gridHeight, gridHeight_eq_sup_entranceScore]

end SixVertexJams.GeometricLPP
