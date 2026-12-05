module

public import HalfSpaceKPZ.Polymer.FullSpaceBlockLimitFromContinuousProfiles
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-! # Admissibility of the deterministic compact initial log profiles -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The limiting initial log height agrees with the continuous finite
profile on the closed support and is negative infinity outside. -/
@[expose] def compactInitialLogProfile (L R : ℝ) (h : C(ℝ,ℝ)) (x : ℝ) : EReal :=
  if x ∈ Icc L R then (h x : EReal) else ⊥

end HalfSpaceKPZ.Polymer
