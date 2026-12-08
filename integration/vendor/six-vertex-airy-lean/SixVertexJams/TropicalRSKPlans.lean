import SixVertexJams.TropicalRSKCells

/-!
# Growth plans for arbitrary down-right boundaries
-/

namespace SixVertexJams.GeometricLPP

/-- Add an unchanged edge before the evolving boundary. -/
def BoundaryGrowth.prepend (b : Bool) {start finish : List Bool} {k : ℕ}
    (plan : BoundaryGrowth start finish k) : BoundaryGrowth (b :: start) (b :: finish) k :=
  match plan with
  | .empty _ => .empty _
  | .addCell (prior := prior) earlier => .addCell (prior := b :: prior) (earlier.prepend b)

/-- Perform two growth plans in order. -/
def BoundaryGrowth.trans {start middle finish : List Bool} {k l : ℕ}
    (p : BoundaryGrowth start middle k) (q : BoundaryGrowth middle finish l) :
    BoundaryGrowth start finish (k + l) :=
  match q with
  | .empty _ => p
  | .addCell earlier => .addCell (p.trans earlier)

private def moveTrueToFront (n : ℕ) (tail : List Bool) :
    BoundaryGrowth (List.replicate n false ++ true :: tail)
      (true :: (List.replicate n false ++ tail)) n :=
  match n with
  | 0 => .empty _
  | n + 1 => .addCell (prior := []) ((moveTrueToFront n tail).prepend false)

/-- A growth plan from the coordinate axes to any specified space-like word. -/
def boundaryAxesPlan (word : List Bool) :
    Σ k, BoundaryGrowth (List.replicate (word.count false) false ++ List.replicate (word.count true) true)
      word k := by
  induction word with
  | nil => exact ⟨0, .empty _⟩
  | cons b word ih =>
    obtain ⟨k, plan⟩ := ih
    cases b
    · refine ⟨k, ?_⟩
      simpa [List.replicate_succ] using plan.prepend false
    · refine ⟨word.count false + k, ?_⟩
      simpa [List.replicate_succ] using
        (moveTrueToFront (word.count false) (List.replicate (word.count true) true)).trans (plan.prepend true)

/-- If the observed word has the chosen rectangle's endpoint coordinates,
it can be obtained by adding cells to its two coordinate axes. -/
def boundaryGrowthOfCounts {word : List Bool} {n m : ℕ}
    (hn : word.count false = n) (hm : word.count true = m) :
    Σ k, BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k :=
  hn ▸ hm ▸ boundaryAxesPlan word

end SixVertexJams.GeometricLPP
