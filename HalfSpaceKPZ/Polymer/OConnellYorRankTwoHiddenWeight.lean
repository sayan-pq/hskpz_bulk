module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The scalar hidden weight for the rank-two OY/Pitman generator -/

noncomputable section
public section

open Real MeasureTheory Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

/-- The two exponentials in the rank-two Givental link. -/
@[expose] noncomputable def oyRankTwoHiddenRight (x v : ℝ) : ℝ := exp (v-x)
@[expose] noncomputable def oyRankTwoHiddenLeft (x v : ℝ) : ℝ := exp (-v-x)

/-- The unnormalized hidden-coordinate kernel with half-gap `x`. -/
@[expose] noncomputable def oyRankTwoHiddenWeight (x v : ℝ) : ℝ :=
  exp (-(oyRankTwoHiddenRight x v+oyRankTwoHiddenLeft x v))

@[expose] noncomputable def oyRankTwoHiddenWeightX (x v : ℝ) : ℝ :=
  (oyRankTwoHiddenRight x v+oyRankTwoHiddenLeft x v)*oyRankTwoHiddenWeight x v

@[expose] noncomputable def oyRankTwoHiddenWeightV (x v : ℝ) : ℝ :=
  (oyRankTwoHiddenLeft x v-oyRankTwoHiddenRight x v)*oyRankTwoHiddenWeight x v

@[expose] noncomputable def oyRankTwoHiddenWeightXX (x v : ℝ) : ℝ :=
  ((oyRankTwoHiddenRight x v+oyRankTwoHiddenLeft x v)^2-
    (oyRankTwoHiddenRight x v+oyRankTwoHiddenLeft x v))*oyRankTwoHiddenWeight x v

@[expose] noncomputable def oyRankTwoHiddenWeightVV (x v : ℝ) : ℝ :=
  ((oyRankTwoHiddenLeft x v-oyRankTwoHiddenRight x v)^2-
    (oyRankTwoHiddenRight x v+oyRankTwoHiddenLeft x v))*oyRankTwoHiddenWeight x v


end HalfSpaceKPZ.Polymer
