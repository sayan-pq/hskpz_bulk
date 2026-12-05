module

public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanClockUpdate

/-! # A cutoff criterion directly in the transformed gap -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- The recomputed clock lies before a cutoff when one feasible point
before it has strictly smaller transformed gap than every late point.
The early witness may be given independently of the next raw clock. -/
theorem rightmostLineEnsembleGeodesic_tropicalPitmanPair_clock_lt_of_transformed_gap
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (i : Fin n)
    {a s t u b Y : ℝ} (has : a ≤ s) (hst : s ≤ t) (hub : u < b)
    (hPrev : rightmostLineEnsembleGeodesic f base n hst i.castSucc.castSucc ≤ u)
    (hNext : rightmostLineEnsembleGeodesic f base n hst i.succ.succ ≤ Y)
    (hGap : let r := base+(n-i.succ.val)
      let g := lineEnsembleTropicalPitmanPair f r a
      ∀ v ∈ Icc b Y, g r u-g (r+1) u < g r v-g (r+1) v) :
    rightmostLineEnsembleGeodesic (lineEnsembleTropicalPitmanPair f (base+(n-i.succ.val)) a)
      base n hst i.castSucc.succ < b := by
  let p := rightmostLineEnsembleGeodesic f base n hst
  let r := base+(n-i.succ.val)
  let g := lineEnsembleTropicalPitmanPair f r a
  let D := g (r+1)-g r
  let x := p i.castSucc.castSucc
  let y := p i.succ.succ
  obtain ⟨v,hv,he⟩ := rightmostLineEnsembleGeodesic_tropicalPitmanPair_update f base n i has hst
  change IsGreatest {w ∈ Icc x y | D w = pitmanRunningMaximum D x y} v at hv
  change rightmostLineEnsembleGeodesic g base n hst = Function.update p i.castSucc.succ v at he
  rw [he,Function.update_self]
  by_contra! hvb
  have hV : v ∈ Icc x y := hv.1.1
  have hU : u ∈ Icc x y := ⟨hPrev,hub.le.trans (hvb.trans hV.2)⟩
  have hMax := (exists_pitmanRunningMaximum_eq D (hV.1.trans hV.2)).2 u hU
  rw [← hv.1.2] at hMax
  have hLate := hGap v ⟨hvb,hV.2.trans hNext⟩
  change g (r+1) u-g r u ≤ g (r+1) v-g r v at hMax
  linarith only [hMax,hLate]

end HalfSpaceKPZ.Polymer
