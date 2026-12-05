module

public import HalfSpaceKPZ.Polymer.BrownianMelonDeletionTail
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The edge-scaled one-driver deletion limit from a raw diameter bound -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Coordinate of the hidden increasing row corresponding to rank (r)
from the top. For (r>d), use the last available rank. -/
@[expose] def brownianMelonDeletionRank (d r : ℕ) : Fin (d+1) :=
  (⟨min d r, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (d+1)).rev

end HalfSpaceKPZ.Polymer
