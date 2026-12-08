import SixVertexJams.TropicalRSKLocal
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Reversibility along a space-like boundary

A boundary is a word of horizontal and vertical edges. A local growth square
replaces a valley by a peak, consumes one cell weight, and preserves the
interlacings on the rest of the boundary.
-/

namespace SixVertexJams.GeometricLPP

abbrev Valley (left right : Shape) :=
  {middle : Shape // ShapeInterlaces left middle ∧ ShapeInterlaces right middle}

abbrev Peak (left right : Shape) :=
  {middle : Shape // ShapeInterlaces middle left ∧ ShapeInterlaces middle right}

/-- The reversible change of the central shape at a boundary corner. -/
def rskCornerEquiv (left right : Shape) : Valley left right × ℕ ≃ Peak left right where
  toFun z := ⟨rskGrow z.1.val left right z.2,
    rskGrow_interlaces z.1.property.1 z.1.property.2 z.2⟩
  invFun z := (⟨rskShrink left right z.val,
    rskShrink_interlaces z.property.1 z.property.2⟩, rskRecoverWeight left right z.val)
  left_inv z := Prod.ext (Subtype.ext (rskShrink_rskGrow z.1.property.1 z.1.property.2 z.2))
    (rskRecoverWeight_rskGrow z.1.val left right z.2)
  right_inv z := Subtype.ext (rskGrow_rskShrink z.property.1 z.property.2)

/-- Boolean `true` gives an edge growing the shape along the boundary. -/
def BoundaryEdge : Bool → Shape → Shape → Prop
  | true, left, right => ShapeInterlaces right left
  | false, left, right => ShapeInterlaces left right

/-- A chain of shapes on a down-right boundary word, with fixed end shapes. -/
def ShapeBoundary : List Bool → Shape → Shape → Type
  | [], left, right => PLift (left = right)
  | b :: tail, left, right => Σ middle : {s : Shape // BoundaryEdge b left s},
      ShapeBoundary tail middle.val right

/-- Local corner growth with a prescribed untouched suffix. -/
def growBoundaryHead (tail : List Bool) (left right : Shape) :
    ShapeBoundary (false :: true :: tail) left right × ℕ ≃
      ShapeBoundary (true :: false :: tail) left right where
  toFun z := by
    obtain ⟨⟨⟨middle, hMiddle⟩, ⟨⟨next, hNext⟩, rest⟩⟩, w⟩ := z
    let peak := rskCornerEquiv left next (⟨middle, hMiddle, hNext⟩, w)
    exact ⟨⟨peak.val, peak.property.1⟩, ⟨⟨next, peak.property.2⟩, rest⟩⟩
  invFun z := by
    obtain ⟨⟨middle, hMiddle⟩, ⟨⟨next, hNext⟩, rest⟩⟩ := z
    let valley := (rskCornerEquiv left next).symm ⟨middle, hMiddle, hNext⟩
    exact (⟨⟨valley.1.val, valley.1.property.1⟩,
      ⟨⟨next, valley.1.property.2⟩, rest⟩⟩, valley.2)
  left_inv z := by
    obtain ⟨⟨⟨middle, hMiddle⟩, ⟨⟨next, hNext⟩, rest⟩⟩, w⟩ := z
    let projection (valley : Valley left next × ℕ) :
        ShapeBoundary (false :: true :: tail) left right × ℕ :=
      (⟨⟨valley.1.val, valley.1.property.1⟩,
        ⟨⟨next, valley.1.property.2⟩, rest⟩⟩, valley.2)
    exact congrArg projection ((rskCornerEquiv left next).symm_apply_apply
      (⟨middle, hMiddle, hNext⟩, w))
  right_inv z := by
    obtain ⟨⟨middle, hMiddle⟩, ⟨⟨next, hNext⟩, rest⟩⟩ := z
    let projection (peak : Peak left next) : ShapeBoundary (true :: false :: tail) left right :=
      ⟨⟨peak.val, peak.property.1⟩, ⟨⟨next, peak.property.2⟩, rest⟩⟩
    exact congrArg projection ((rskCornerEquiv left next).apply_symm_apply ⟨middle, hMiddle, hNext⟩)

/-- Local corner growth with arbitrary untouched prior and suffix. -/
def growBoundary (prior suffix : List Bool) (left right : Shape) :
    ShapeBoundary (prior ++ false :: true :: suffix) left right × ℕ ≃
      ShapeBoundary (prior ++ true :: false :: suffix) left right :=
  match prior with
  | [] => growBoundaryHead suffix left right
  | _ :: tail => Equiv.sigmaProdDistrib _ ℕ |>.trans
      (Equiv.sigmaCongrRight fun next => growBoundary tail suffix next.val right)

/-- Each step of the plan adds a cell. The words record the initial and final
space-like boundaries and the index records the number of added cells. -/
inductive BoundaryGrowth : List Bool → List Bool → ℕ → Type
  | empty (word : List Bool) : BoundaryGrowth word word 0
  | addCell {word : List Bool} {n : ℕ} {prior suffix : List Bool}
      (earlier : BoundaryGrowth word (prior ++ false :: true :: suffix) n) :
      BoundaryGrowth word (prior ++ true :: false :: suffix) (n + 1)

/-- Tropical RSK along a chosen finite order of growth squares. -/
def boundaryGrowthEquiv {start finish : List Bool} {n : ℕ} (plan : BoundaryGrowth start finish n)
    (left right : Shape) : ShapeBoundary start left right × (Fin n → ℕ) ≃
      ShapeBoundary finish left right :=
  match plan with
  | .empty _ => Equiv.prodUnique _ _
  | .addCell (prior := prior) (suffix := suffix) earlier =>
      (Equiv.prodCongr (Equiv.refl _) ((Fin.snocEquiv (fun _ : Fin (_ + 1) => ℕ)).symm.trans (Equiv.prodComm _ _))).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongr (boundaryGrowthEquiv earlier left right) (Equiv.refl _)).trans
          (growBoundary prior suffix left right)))

end SixVertexJams.GeometricLPP
