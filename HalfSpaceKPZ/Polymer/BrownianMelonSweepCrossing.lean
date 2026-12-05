module

public import HalfSpaceKPZ.Polymer.BrownianMelonDysonEdge
public import HalfSpaceKPZ.Polymer.BrownianMelonRectanglePath
public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanRecord
public import HalfSpaceKPZ.Polymer.LineEnsembleRightmostAffine

/-! # A Brownian driver record criterion for a melon crossing -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The cumulative record increases along the first sweep through the
specified number of adjacent pairs of the Brownian driver array. -/
@[expose] def brownianMelonSweepRecords (k p : ℕ) (X : ℕ → ℝ)
    (w : ℕ → C(ℝ≥0,ℝ)) : Prop :=
  ∀ j < p,
    let g := lineEnsembleTropicalPitmanSequence (brownianMelonDriverLines w) 0
      (lineEnsembleTropicalSweepOrder (k-j) j)
    let r := k-(j+1)
    let d := g (r+1)-g r
    pitmanRunningMaximum d 0 (X j) < pitmanRunningMaximum d 0 (X (j+1))

end HalfSpaceKPZ.Polymer
