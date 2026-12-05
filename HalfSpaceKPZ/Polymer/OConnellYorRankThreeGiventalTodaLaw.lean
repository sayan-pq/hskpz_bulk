module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeMixedStep
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCausalRestart
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalUpperToda

/-! # From the three-line entrance branching law to its exact Toda bridges -/

public section

open ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

theorem actualOYWhittakerTodaLaw_rankThree_of_earlyBranch
    (h : ActualOYGiventalEarlyBranchAtRank 1) : ActualOYWhittakerTodaLawAt 2 := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  exact actualOYWhittakerTodaLawAt_succ_of_earlyBranch oyGiventalMixedStepLaw_rankThree
    actualOYGiventalGridRestartAtRank_rankThree h

theorem actualOYRankedTodaBridgeLaw_rankThree_of_earlyBranch
    (h : ActualOYGiventalEarlyBranchAtRank 1) : ActualOYRankedTodaBridgeLawAt 2 :=
  actualOYRankedTodaBridgeLaw_at_of_hTransform 2
    (actualOYWhittakerTodaLaw_rankThree_of_earlyBranch h).to_hTransform

end HalfSpaceKPZ.Polymer
