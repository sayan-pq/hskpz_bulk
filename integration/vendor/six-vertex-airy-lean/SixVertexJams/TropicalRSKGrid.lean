import SixVertexJams.TropicalRSKLaw
import SixVertexJams.GeometricLPPGrid

/-!
# The top rank and lattice embedding of the RSK growth boundary
-/

namespace SixVertexJams.GeometricLPP

/-- Complete max-plus growth grid of partitions. The axes carry the empty
partition and the bulk cell coordinates index the geometric weights. -/
def rskGridShape (w : ℕ → ℕ → ℕ) : ℕ → ℕ → Shape
  | 0, _ => zeroShape
  | _ + 1, 0 => zeroShape
  | i + 1, j + 1 => rskGrow (rskGridShape w i j) (rskGridShape w (i + 1) j)
      (rskGridShape w i (j + 1)) (w i j)

@[simp] theorem rskGridShape_left (w : ℕ → ℕ → ℕ) (j : ℕ) :
    rskGridShape w 0 j = zeroShape := by rw [rskGridShape]

@[simp] theorem rskGridShape_bottom (w : ℕ → ℕ → ℕ) (i : ℕ) :
    rskGridShape w i 0 = zeroShape := by cases i <;> rw [rskGridShape]

@[simp] theorem rskGridShape_bulk (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    rskGridShape w (i + 1) (j + 1) =
      rskGrow (rskGridShape w i j) (rskGridShape w (i + 1) j)
        (rskGridShape w i (j + 1)) (w i j) := by rw [rskGridShape]

theorem rskGridShape_interlaces (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    ShapeInterlaces (rskGridShape w (i + 1) j) (rskGridShape w i j) ∧
    ShapeInterlaces (rskGridShape w i (j + 1)) (rskGridShape w i j) := by
  constructor
  · cases j with
    | zero => simpa using zeroShape_interlaces
    | succ j =>
      rw [rskGridShape_bulk]
      exact (rskGrow_interlaces (rskGridShape_interlaces w i j).1
        (rskGridShape_interlaces w i j).2 (w i j)).2
  · cases i with
    | zero => simpa using zeroShape_interlaces
    | succ i =>
      rw [rskGridShape_bulk]
      exact (rskGrow_interlaces (rskGridShape_interlaces w i j).1
        (rskGridShape_interlaces w i j).2 (w i j)).1
termination_by i + j

/-- The top rank is the ordinary grid last-passage height. -/
theorem rskGridShape_top_eq_gridHeight (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    rskGridShape w i j 0 = gridHeight (fun _ => 0) (fun _ => 0) w i j := by
  cases i with
  | zero => simp [zeroShape]
  | succ i =>
    cases j with
    | zero => simp [zeroShape, gridHeight_bottom]
    | succ j =>
      rw [rskGridShape_bulk, gridHeight_bulk, rskGrow,
        rskGridShape_top_eq_gridHeight w (i + 1) j, rskGridShape_top_eq_gridHeight w i (j + 1)]
termination_by i + j

/-- A right edge is true and a downward edge is false. -/
def boundaryStep (b : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if b then (p.1 + 1, p.2) else (p.1, p.2 - 1)

def boundaryPosition : List Bool → (ℕ × ℕ) → ℕ × ℕ
  | [], p => p
  | b :: rest, p => boundaryPosition rest (boundaryStep b p)

/-- Read a typed shape chain as a grid boundary starting at its first vertex. -/
def boundaryAgrees (G : ℕ → ℕ → Shape) : {word : List Bool} → {left right : Shape} →
    (ℕ × ℕ) → ShapeBoundary word left right → Prop
  | [], left, _, p, _ => left = G p.1 p.2
  | b :: _, left, _, p, s =>
      left = G p.1 p.2 ∧ boundaryAgrees G (boundaryStep b p) s.2

theorem boundaryAgrees_left {G : ℕ → ℕ → Shape} {word : List Bool}
    {left right : Shape} {p : ℕ × ℕ} {s : ShapeBoundary word left right}
    (h : boundaryAgrees G p s) : left = G p.1 p.2 := by
  cases word with
  | nil => exact h
  | cons => exact h.1

/-- Cell below and right of the vertex at which a valley is replaced by a peak. -/
def boundaryCornerCell (prior : List Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  let q := boundaryPosition prior p
  (q.1, q.2 - 1)

theorem growBoundary_agrees_grid {w : ℕ → ℕ → ℕ} {prior suffix : List Bool}
    {left right : Shape} {p : ℕ × ℕ}
    (hy : (prior ++ false :: true :: suffix).count false ≤ p.2)
    (s : ShapeBoundary (prior ++ false :: true :: suffix) left right)
    (hs : boundaryAgrees (rskGridShape w) p s) :
    let cell := boundaryCornerCell prior p
    boundaryAgrees (rskGridShape w) p (growBoundary prior suffix left right (s, w cell.1 cell.2)) := by
  induction prior generalizing p left with
  | nil =>
    obtain ⟨x,y⟩ := p
    obtain ⟨⟨prev,hPrev⟩,⟨⟨next,hNext⟩,rest⟩⟩ := s
    have hy' : 0 < y := by simp at hy; omega
    obtain ⟨j,rfl⟩ : ∃ j, y = j + 1 := ⟨y - 1, by omega⟩
    simp only [List.nil_append, boundaryAgrees, boundaryStep, Bool.false_eq_true, if_false,
      if_true, Nat.add_sub_cancel] at hs
    change left = rskGridShape w x (j + 1) ∧ prev = rskGridShape w x j ∧
      boundaryAgrees (rskGridShape w) (x + 1, j) rest at hs
    obtain ⟨hL,hP,hRest⟩ := hs
    have hN := boundaryAgrees_left hRest
    change next = rskGridShape w (x + 1) j at hN
    simp only [List.nil_append, boundaryAgrees, boundaryStep, Bool.false_eq_true, if_false,
      if_true, Nat.add_sub_cancel]
    change left = rskGridShape w x (j + 1) ∧
      rskGrow prev left next (w x j) = rskGridShape w (x + 1) (j + 1) ∧
      boundaryAgrees (rskGridShape w) (x + 1, j) rest
    refine ⟨hL, ?_, hRest⟩
    rw [hP,hL,hN,rskGridShape_bulk]
    funext i
    cases i <;> simp [rskGrow, max_comm, min_comm]
  | cons b prior ih =>
    obtain ⟨⟨next,hNext⟩,rest⟩ := s
    change left = rskGridShape w p.1 p.2 ∧
      boundaryAgrees (rskGridShape w) (boundaryStep b p) rest at hs
    have hbound : (prior ++ false :: true :: suffix).count false ≤ (boundaryStep b p).2 := by
      cases b <;> simp [boundaryStep] at hy ⊢ <;> omega
    exact ⟨hs.1, ih hbound rest hs.2⟩

/-- Coordinates of the successive weights used by a growth plan. -/
def boundaryGrowthCells {start finish : List Bool} {k : ℕ}
    (plan : BoundaryGrowth start finish k) (p : ℕ × ℕ) : Fin k → ℕ × ℕ :=
  match plan with
  | .empty _ => Fin.elim0
  | .addCell (prior := prior) earlier =>
      Fin.snoc (boundaryGrowthCells earlier p) (boundaryCornerCell prior p)

theorem BoundaryGrowth.count_false_eq {start finish : List Bool} {k : ℕ}
    (plan : BoundaryGrowth start finish k) : finish.count false = start.count false := by
  induction plan with
  | empty => rfl
  | addCell _ ih => simpa [List.count_append] using ih

/-- Each stage of a growth plan agrees with the actual grid if the initial
boundary agrees and the weight supplied at each update is its cell's weight. -/
theorem boundaryGrowthEquiv_agrees_grid {start finish : List Bool} {k : ℕ}
    (plan : BoundaryGrowth start finish k) (w : ℕ → ℕ → ℕ)
    {left right : Shape} {p : ℕ × ℕ} (hy : start.count false ≤ p.2)
    (s : ShapeBoundary start left right) (hs : boundaryAgrees (rskGridShape w) p s) :
    boundaryAgrees (rskGridShape w) p (boundaryGrowthEquiv plan left right
      (s, fun i => w (boundaryGrowthCells plan p i).1 (boundaryGrowthCells plan p i).2)) := by
  induction plan with
  | empty => exact hs
  | @addCell k prior suffix earlier ih =>
    let c := boundaryCornerCell prior p
    let f (i : Fin k) := w (boundaryGrowthCells earlier p i).1 (boundaryGrowthCells earlier p i).2
    let v (i : Fin (k + 1)) := w (boundaryGrowthCells (.addCell earlier) p i).1
      (boundaryGrowthCells (.addCell earlier) p i).2
    have hInit : Fin.init v = f := by
      funext i
      simp [v, f, boundaryGrowthCells, Fin.init]
    have hLast : v (Fin.last k) = w c.1 c.2 := by
      simp [v, c, boundaryGrowthCells]
    change boundaryAgrees (rskGridShape w) p (growBoundary prior suffix left right
      (boundaryGrowthEquiv earlier left right (s, Fin.init v), v (Fin.last k)))
    rw [hInit, hLast]
    exact growBoundary_agrees_grid (earlier.count_false_eq.symm ▸ hy) _ ih

private theorem zeroShapeBoundary_agrees_bottom (w : ℕ → ℕ → ℕ) (x m : ℕ) :
    boundaryAgrees (rskGridShape w) (x, 0) (zeroShapeBoundary (List.replicate m true)) := by
  induction m generalizing x with
  | zero => exact (rskGridShape_bottom w x).symm
  | succ m ih =>
    exact ⟨(rskGridShape_bottom w x).symm, ih (x + 1)⟩

theorem zeroShapeBoundary_agrees_axes (w : ℕ → ℕ → ℕ) (n m : ℕ) :
    boundaryAgrees (rskGridShape w) (0, n)
      (zeroShapeBoundary (List.replicate n false ++ List.replicate m true)) := by
  induction n with
  | zero => exact zeroShapeBoundary_agrees_bottom w 0 m
  | succ n ih =>
    exact ⟨(rskGridShape_left w (n + 1)).symm, ih⟩

/-- Joint boundary law concerns the same field whose highest curve is the
ordinary geometric last-passage field. -/
theorem geometricBoundaryEquiv_agrees_grid {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    (w : ℕ → ℕ → ℕ) :
    let cells := boundaryGrowthCells plan (0, n)
    boundaryAgrees (rskGridShape w) (0, n) (geometricBoundaryEquiv plan
      (fun i => w (cells i).1 (cells i).2)) := by
  exact boundaryGrowthEquiv_agrees_grid plan w (by simp [List.count_replicate]) _ (zeroShapeBoundary_agrees_axes w n m)

end SixVertexJams.GeometricLPP
