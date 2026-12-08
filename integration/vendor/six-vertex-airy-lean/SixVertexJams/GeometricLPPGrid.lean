import SixVertexJams.GeometricLastPassage

/-!
# A grid form of geometric last passage

The rectangular row sweep agrees with the pointwise max-plus recurrence.
This form exposes the boundary values and the entrance to each interior path.
-/

namespace SixVertexJams.GeometricLPP

open scoped BigOperators

/-- The value at a grid site with prescribed bottom and left heights.
The weight at the bulk vertex `(i+1,j+1)` is `w i j`. -/
def gridHeight (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => v j
  | i + 1, 0 => h (i + 1)
  | i + 1, j + 1 => max (gridHeight h v w (i + 1) j) (gridHeight h v w i (j + 1)) + w i j
termination_by i j => i + j

@[simp] theorem gridHeight_left (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (j : ℕ) :
    gridHeight h v w 0 j = v j := by rw [gridHeight]

@[simp] theorem gridHeight_bottom (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (i : ℕ) (h₀ : h 0 = v 0) :
    gridHeight h v w i 0 = h i := by
  cases i with
  | zero => simpa using h₀.symm
  | succ i => rw [gridHeight]

@[simp] theorem gridHeight_bulk (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    gridHeight h v w (i + 1) (j + 1) =
      max (gridHeight h v w (i + 1) j) (gridHeight h v w i (j + 1)) + w i j := by
  rw [gridHeight]

/-- A finite increment sequence, extended by zero outside its index set. -/
def finiteIncrement {m : ℕ} (f : Fin m → ℕ) (i : ℕ) : ℕ :=
  if h : i < m then f ⟨i, h⟩ else 0

@[simp] theorem finiteIncrement_apply {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    finiteIncrement f i = f i := dif_pos i.isLt

/-- The `k`-th accumulated boundary height. -/
def gridBoundary {m : ℕ} (f : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ s ∈ Finset.range k, finiteIncrement f s

@[simp] theorem gridBoundary_zero {m : ℕ} (f : Fin m → ℕ) : gridBoundary f 0 = 0 := by
  simp [gridBoundary]

theorem gridBoundary_step {m : ℕ} (f : Fin m → ℕ) (k : ℕ) :
    gridBoundary f (k + 1) = gridBoundary f k + finiteIncrement f k := by
  exact Finset.sum_range_succ _ _

theorem incrementProfile_zero {m : ℕ} (base : ℕ) (f : Fin m → ℕ) :
    incrementProfile m base f 0 = base := by
  cases m <;> simp [incrementProfile]

theorem incrementProfile_step {m : ℕ} (base : ℕ) (f : Fin m → ℕ) (i : Fin m) :
    incrementProfile m base f i.succ = incrementProfile m base f i.castSucc + f i := by
  induction m generalizing base with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [incrementProfile, incrementProfile_zero]
    · simp only [incrementProfile, Fin.cons_succ, Fin.castSucc_succ]
      exact ih _ _ j

theorem incrementProfile_eq_gridBoundary {m : ℕ} (base : ℕ) (f : Fin m → ℕ) (i : Fin (m+1)) :
    incrementProfile m base f i = base + gridBoundary f i := by
  refine Fin.induction ?_ (fun k hk => ?_) i
  · simp [incrementProfile_zero]
  · rw [incrementProfile_step, hk]
    change base + gridBoundary f k + f k = base + gridBoundary f (k.val + 1)
    rw [gridBoundary_step, finiteIncrement_apply, Nat.add_assoc]

theorem advancePassageRow_zero {m : ℕ} (below : Fin (m+1) → ℕ) (left : ℕ) (w : Fin m → ℕ) :
    advancePassageRow m below left w 0 = left := by
  cases m <;> simp [advancePassageRow]

theorem advancePassageRow_step {m : ℕ} (below : Fin (m+1) → ℕ) (left : ℕ) (w : Fin m → ℕ) (i : Fin m) :
    advancePassageRow m below left w i.succ =
      max (below i.succ) (advancePassageRow m below left w i.castSucc) + w i := by
  induction m generalizing left with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [advancePassageRow, advancePassageRow_zero]
    · simp only [advancePassageRow, Fin.cons_succ, Fin.castSucc_succ]
      exact ih _ _ _ j

theorem advancePassageRow_eq_of_recurrence {m : ℕ} (below above : Fin (m+1) → ℕ)
    (left : ℕ) (w : Fin m → ℕ) (h₀ : above 0 = left)
    (hstep : ∀ i : Fin m, above i.succ = max (below i.succ) (above i.castSucc) + w i) :
    advancePassageRow m below left w = above := by
  funext i
  refine Fin.induction (by rw [advancePassageRow_zero, h₀]) (fun k hk => ?_) i
  rw [advancePassageRow_step, hk, hstep]

/-- Extend the bulk of a finite rectangle by zero. -/
def gridWeight {m n : ℕ} (w : Fin n → Fin m → ℕ) (i j : ℕ) : ℕ :=
  if h : j < n then finiteIncrement (w ⟨j, h⟩) i else 0

@[simp] theorem gridWeight_apply {m n : ℕ} (w : Fin n → Fin m → ℕ) (i : Fin m) (j : Fin n) :
    gridWeight w i j = w j i := by
  simp [gridWeight]

private theorem passageTop_eq_of_rows (m n : ℕ) (G : ℕ → Fin (m+1) → ℕ)
    (left : Fin n → ℕ) (w : Fin n → Fin m → ℕ)
    (hBase : ∀ j : Fin n, G (j.val + 1) 0 = G j.val 0 + left j)
    (hStep : ∀ j : Fin n, ∀ i : Fin m,
      G (j.val + 1) i.succ = max (G j.val i.succ) (G (j.val + 1) i.castSucc) + w j i) :
    passageTop m n (G 0) (G 0 0) left w = G n := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    have hNext : advancePassageRow m (G 0) (G 0 0 + left 0) (w 0) = G 1 :=
      advancePassageRow_eq_of_recurrence _ _ _ _ (hBase 0) (hStep 0)
    dsimp only [passageTop]
    have hz : G 1 0 = G 0 0 + left 0 := hBase 0
    rw [hNext, ← hz]
    exact ih (fun j => G (j + 1)) (fun j => left j.succ) (fun j => w j.succ)
      (fun j => hBase j.succ) (fun j => hStep j.succ)

theorem lastPassage_eq_gridHeight (m n : ℕ) (x : Rectangle m n) :
    lastPassage m n x =
      gridHeight (gridBoundary x.1) (gridBoundary x.2.1) (gridWeight x.2.2) m n := by
  let h := gridBoundary x.1
  let v := gridBoundary x.2.1
  let w := gridWeight x.2.2
  let G (j : ℕ) (i : Fin (m+1)) := gridHeight h v w i j
  have h₀ : h 0 = v 0 := by simp [h, v]
  have hBottom : incrementProfile m 0 x.1 = G 0 := by
    funext i
    rw [incrementProfile_eq_gridBoundary, zero_add]
    exact (gridHeight_bottom h v w i h₀).symm
  have hLeft (j : Fin n) : G (j.val + 1) 0 = G j.val 0 + x.2.1 j := by
    change gridHeight h v w 0 (j.val + 1) = gridHeight h v w 0 j.val + x.2.1 j
    rw [gridHeight_left, gridHeight_left]
    dsimp only [v]
    rw [gridBoundary_step, finiteIncrement_apply]
  have hBulk (j : Fin n) (i : Fin m) :
      G (j.val + 1) i.succ = max (G j.val i.succ) (G (j.val + 1) i.castSucc) + x.2.2 j i := by
    change gridHeight h v w (i.val + 1) (j.val + 1) =
      max (gridHeight h v w (i.val + 1) j.val) (gridHeight h v w i.val (j.val + 1)) + x.2.2 j i
    rw [gridHeight_bulk]
    dsimp only [w]
    rw [gridWeight_apply]
  have hBase : G 0 0 = 0 := by simp [G, v]
  unfold lastPassage
  rw [hBottom]
  have hTop := passageTop_eq_of_rows m n G x.2.1 x.2.2 hLeft hBulk
  rw [hBase] at hTop
  rw [hTop]
  rfl

end SixVertexJams.GeometricLPP
