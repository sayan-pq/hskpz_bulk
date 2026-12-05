module

public import HalfSpaceKPZ.Polymer.TropicalIntegralAscendingSweep
public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanInverse

/-! # Terminal marks of a Pitman sweep from its two adjacent rows -/

noncomputable section
public section

open Finset Set

namespace HalfSpaceKPZ.Polymer

/-- The running maximum used in the specified step of an ascending sweep. -/
@[expose] def tropicalAscendingSweepMark (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (j : ℕ) : ℝ → ℝ :=
  let g := tropicalAscendingSweep f a j
  pitmanRunningMaximum (g (j+1)-g j) a

end HalfSpaceKPZ.Polymer
