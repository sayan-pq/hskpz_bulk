module

public import HalfSpaceKPZ.Probability.BrownianHardAffineExteriorTaper

/-! # Pin tolerances and a localized lower-wall tolerance for hard redraws -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Add the same constant to each endpoint and the exterior lower path. -/
@[expose] def translateBrownianCompactOneLowerParameters {m : ℕ} {T : ℝ≥0}
    (d : ℝ) (p : BrownianCompactOneLowerParameters m T) : BrownianCompactOneLowerParameters m T :=
  ((fun i ↦ p.1.1 i+d,fun i ↦ p.1.2 i+d),p.2+ContinuousMap.const _ d)

end HalfSpaceKPZ
