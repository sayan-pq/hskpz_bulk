module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankTwoMixedStep
public import HalfSpaceKPZ.Polymer.OConnellYorRankOneCausalRestart
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalCausalRestart
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFullHistory
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalUpperToda

/-! # The Whittaker law of the first two rows by adjacent-rank induction -/

public section

open ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The actual two-line process has the exact Whittaker ground state in
its finite-dimensional Toda law. -/
theorem actualOYWhittakerTodaLaw_rankTwo : ActualOYWhittakerTodaLawAt 1 := by
  let _ := isMarkovKernel_oyRankOneFiniteKernel
  exact actualOYWhittakerTodaLawAt_succ_of_earlyBranch oyGiventalMixedStepLaw_rankTwo
    (actualOYGiventalGridRestartAtRank_of_lowerPathRestart actualOYLowerPathRestart_rankOne)
    actualOYRankedGiventalFilter_rankTwo.to_earlyBranch

end HalfSpaceKPZ.Polymer
