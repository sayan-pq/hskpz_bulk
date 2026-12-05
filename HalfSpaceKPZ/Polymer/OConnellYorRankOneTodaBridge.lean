module

public import HalfSpaceKPZ.Polymer.OConnellYorRankOneTodaLaw
public import HalfSpaceKPZ.Polymer.OConnellYorTodaDynamics

/-! # The actual one-line OY pinned Toda bridge law -/

public section

namespace HalfSpaceKPZ.Polymer

/-- The actual one-line OY path has the Toda bridge conditional law
on each compact positive-time window. -/
theorem actualOYRankedTodaBridgeLaw_rankOne : ActualOYRankedTodaBridgeLawAt 0 :=
  actualOYRankedTodaBridgeLaw_at_of_hTransform 0 actualOYRankedTodaHTransform_rankOne

end HalfSpaceKPZ.Polymer
