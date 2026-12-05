module

public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanClock

/-! # Running records bound melon jump clocks -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- An optimizing transformed two-line jump occurs before the running raw
maximum has risen beyond its value at the preceding jump. -/
theorem tropicalPitmanPair_clock_runningMaximum_eq (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {a s t u : ℝ} (has : a ≤ s) (hu : u ∈ Icc s t)
    (hU : let g := lineEnsembleTropicalPitmanPair f base a
      g (base+1) u-g base u = pitmanRunningMaximum (g (base+1)-g base) s t) :
    let d := f (base+1)-f base
    pitmanRunningMaximum d a u = pitmanRunningMaximum d a s := by
  intro d
  rcases tropicalPitmanPair_clock_cases f base has hu hU with ⟨hBA,_⟩|⟨_,_,hM,_⟩
  · obtain ⟨⟨v,hv,he⟩,_⟩ := exists_pitmanRunningMaximum_eq d (has.trans hu.1)
    apply le_antisymm _ (pitmanRunningMaximum_mono d has hu.1)
    rw [← he]
    rcases le_total v s with hvs|hsv
    · exact (exists_pitmanRunningMaximum_eq d has).2 v ⟨hv.1,hvs⟩
    · exact ((exists_pitmanRunningMaximum_eq d (hu.1.trans hu.2)).2 v
        ⟨hsv,hv.2.trans hu.2⟩).trans hBA
  · exact hM

/-- A single strict record increase between an upper bound for the previous
jump and a proposed crossing time forces the transformed jump to precede
that crossing time. -/
theorem rightmostLineEnsembleGeodesic_tropicalPitmanPair_clock_lt_of_record
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (i : Fin n)
    {a s t X b : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (hPrev : rightmostLineEnsembleGeodesic f base n hst i.castSucc.castSucc ≤ X)
    (hXb : X ≤ b)
    (hRecord : let r := base+(n-i.succ.val)
      let d := f (r+1)-f r
      pitmanRunningMaximum d a X < pitmanRunningMaximum d a b) :
    rightmostLineEnsembleGeodesic
      (lineEnsembleTropicalPitmanPair f (base+(n-i.succ.val)) a)
      base n hst i.castSucc.succ < b := by
  let r := base+(n-i.succ.val)
  let g := lineEnsembleTropicalPitmanPair f r a
  let p := rightmostLineEnsembleGeodesic g base n hst
  let d := f (r+1)-f r
  let D := g (r+1)-g r
  let u := p i.castSucc.succ
  let x := p i.castSucc.castSucc
  let y := p i.succ.succ
  have hp := (isGreatest_rightmostLineEnsembleGeodesic g base n hst).1
  have hxs : a ≤ x := has.trans (hp.1.2.1 ▸ hp.1.1 (Fin.zero_le _))
  have hu : u ∈ Icc x y := ⟨hp.1.1 (by change i.val ≤ i.val+1; omega),
    hp.1.1 (by change i.val+1 ≤ i.val+1+1; omega)⟩
  have hU : D u = pitmanRunningMaximum D x y :=
    lineEnsembleGeodesic_clock_maximizes_gap g hp i
  have hOrder : ∀ q ∈ ([r] : List ℕ), base ≤ q ∧ q < base+n := by
    intro q hq
    rw [List.mem_singleton] at hq
    subst q
    have := i.isLt
    simp only [r,Fin.val_succ]
    omega
  have hClock : p ≤ rightmostLineEnsembleGeodesic f base n hst :=
    rightmostLineEnsembleGeodesic_tropicalPitmanSequence_le f base n [r] hOrder has hst
  have hxX : x ≤ X := (hClock i.castSucc.castSucc).trans hPrev
  have hFlat : pitmanRunningMaximum d a u = pitmanRunningMaximum d a x :=
    tropicalPitmanPair_clock_runningMaximum_eq f r hxs hu hU
  change u < b
  by_contra! hbu
  have h₁ := pitmanRunningMaximum_mono d hxs hxX
  have h₂ := pitmanRunningMaximum_mono d (hxs.trans (hxX.trans hXb)) hbu
  exact (hRecord.trans_le h₂).not_ge (hFlat.trans_le h₁)

/-- Dividing a bottom-to-top sweep after its first `p` adjacent transforms. -/
theorem lineEnsembleTropicalSweepOrder_split (base p q : ℕ) :
    lineEnsembleTropicalSweepOrder base (p+q) =
      lineEnsembleTropicalSweepOrder (base+q) p ++ lineEnsembleTropicalSweepOrder base q := by
  induction q generalizing base with
  | zero => simp [lineEnsembleTropicalSweepOrder]
  | succ q ih =>
    rw [show p+(q+1) = (p+q)+1 by omega,lineEnsembleTropicalSweepOrder,ih,
      lineEnsembleTropicalSweepOrder,List.append_assoc]
    rw [show base+1+q = base+(q+1) by omega]

end HalfSpaceKPZ.Polymer
