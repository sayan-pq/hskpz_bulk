module

public import HalfSpaceKPZ.Polymer.BrownianPitmanRecordDisintegration

/-! # The reflected gap clock on a local neighbor interval -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- If the running maximum increases on the local interval, the
reflected rightmost clock is early exactly when the raw running
maximum has already increased at the queried cut. -/
theorem pitmanRightmostGapClock_lt_iff_runningMaximum_lt_of_terminalRise
    (d : C(ℝ,ℝ)) {a X b Y : ℝ} (ha : a ≤ X) (hXb : X ≤ b) (hbY : b ≤ Y)
    (hRise : pitmanRunningMaximum d a X < pitmanRunningMaximum d a Y) :
    let R : C(ℝ,ℝ) := ⟨fun u ↦ 2*pitmanRunningMaximum d a u-d u,
      ((continuous_pitmanRunningMaximum d a).const_mul 2).sub d.continuous⟩
    pitmanRightmostGapClock (-R) X Y < b ↔
      pitmanRunningMaximum d a X < pitmanRunningMaximum d a b := by
  intro R
  have hInv : pitmanRunningMaximum d a X =
      min (pitmanRunningMaximum d a Y) (pitmanFutureMinimum R Y X) := by
    rw [pitmanFutureMinimum_eq_sInf R (hXb.trans hbY)]
    exact pitmanRunningMaximum_eq_min_futureGap d ha (hXb.trans hbY)
  have hMark : pitmanFutureMinimum R Y X < pitmanRunningMaximum d a Y := by
    by_contra! h
    rw [min_eq_left h] at hInv
    exact hRise.ne hInv
  have h := pitmanRunningMaximum_lt_iff_rightmostGapClock_lt_and_terminalMark d ha hXb hbY
  change pitmanRunningMaximum d a X < pitmanRunningMaximum d a b ↔
    pitmanRightmostGapClock (-R) X Y < b ∧ pitmanFutureMinimum R Y X < pitmanRunningMaximum d a Y at h
  rw [h,and_iff_left hMark]

/-- When there is a new raw record before the local terminal, the
reflected rightmost clock is the infimum of its raw upcrossing times. -/
theorem pitmanRightmostGapClock_eq_sInf_runningMaximum_upcrossing
    (d : C(ℝ,ℝ)) {a X Y : ℝ} (ha : a ≤ X) (hXY : X ≤ Y)
    (hRise : pitmanRunningMaximum d a X < pitmanRunningMaximum d a Y) :
    let R : C(ℝ,ℝ) := ⟨fun u ↦ 2*pitmanRunningMaximum d a u-d u,
      ((continuous_pitmanRunningMaximum d a).const_mul 2).sub d.continuous⟩
    pitmanRightmostGapClock (-R) X Y =
      sInf {b | b ∈ Icc X Y ∧ pitmanRunningMaximum d a X < pitmanRunningMaximum d a b} := by
  intro R
  let C := pitmanRightmostGapClock (-R) X Y
  let E := {b | b ∈ Icc X Y ∧ pitmanRunningMaximum d a X < pitmanRunningMaximum d a b}
  have hE : Y ∈ E := ⟨⟨hXY,le_rfl⟩,hRise⟩
  have hBound : BddBelow E := ⟨X,fun _ h ↦ h.1.1⟩
  have hC : C ∈ Icc X Y := (isGreatest_pitmanRightmostGapClock (-R) hXY).1.1
  have hLocal (b : ℝ) (hb : b ∈ Icc X Y) : C < b ↔ b ∈ E := by
    exact (pitmanRightmostGapClock_lt_iff_runningMaximum_lt_of_terminalRise d ha hb.1 hb.2 hRise).trans
      ⟨fun h ↦ ⟨hb,h⟩,fun h ↦ h.2⟩
  change C = sInf E
  apply le_antisymm
  · exact le_csInf ⟨Y,hE⟩ fun b hb ↦ ((hLocal b hb.1).mpr hb).le
  · by_contra! h
    obtain ⟨b,hCb,hbInf⟩ := exists_between h
    have hb : b ∈ Icc X Y := ⟨hC.1.trans hCb.le,hbInf.le.trans (csInf_le hBound hE)⟩
    exact hbInf.not_ge (csInf_le hBound ((hLocal b hb).mp hCb))

/-- In the absence of a new raw record, the reflected clock is the
rightmost maximum of the raw input restricted to the same interval. -/
theorem pitmanRightmostGapClock_eq_raw_of_terminalFrozen
    (d : C(ℝ,ℝ)) {a X Y : ℝ} (ha : a ≤ X) (hXY : X ≤ Y)
    (hFrozen : pitmanRunningMaximum d a Y = pitmanRunningMaximum d a X) :
    let R : C(ℝ,ℝ) := ⟨fun u ↦ 2*pitmanRunningMaximum d a u-d u,
      ((continuous_pitmanRunningMaximum d a).const_mul 2).sub d.continuous⟩
    pitmanRightmostGapClock (-R) X Y = pitmanRightmostGapClock d X Y := by
  intro R
  let M := pitmanRunningMaximum d a
  let U := pitmanRightmostGapClock (-R) X Y
  let V := pitmanRightmostGapClock d X Y
  have hFlat (v : ℝ) (hv : v ∈ Icc X Y) : M v = M X :=
    le_antisymm ((pitmanRunningMaximum_mono d (ha.trans hv.1) hv.2).trans_eq hFrozen)
      (pitmanRunningMaximum_mono d ha hv.1)
  have hValue (v : ℝ) (hv : v ∈ Icc X Y) : (-R) v = d v-2*M X := by
    change -(2*M v-d v) = _
    rw [hFlat v hv]
    ring
  have hU := isGreatest_pitmanRightmostGapClock (-R) hXY
  have hV := isGreatest_pitmanRightmostGapClock d hXY
  have hu : U ∈ Icc X Y := hU.1.1
  have hv : V ∈ Icc X Y := hV.1.1
  have hMax : pitmanRunningMaximum (-R) X Y = pitmanRunningMaximum d X Y-2*M X := by
    have hup := (exists_pitmanRunningMaximum_eq d hXY).2 U hu
    have hvp := (exists_pitmanRunningMaximum_eq (-R) hXY).2 V hv
    have hu' : (-R) U = pitmanRunningMaximum (-R) X Y := hU.1.2
    have hv' : d V = pitmanRunningMaximum d X Y := hV.1.2
    rw [hValue V hv,hv'] at hvp
    rw [hValue U hu] at hu'
    linarith only [hup,hvp,hu']
  change U = V
  apply le_antisymm
  · apply hV.2
    refine ⟨hu,?_⟩
    have h : (-R) U = pitmanRunningMaximum (-R) X Y := hU.1.2
    rw [hValue U hu,hMax] at h
    linarith only [h]
  · apply hU.2
    refine ⟨hv,?_⟩
    rw [hValue V hv,hMax]
    exact congrArg (fun y : ℝ ↦ y-2*M X) hV.1.2

/-- The actual adjacent geodesic update uses the first raw upcrossing
when the maximum rises between its old neighbors, and the rightmost
raw maximum on that interval when the running maximum is frozen. -/
theorem rightmostLineEnsembleGeodesic_tropicalPitmanPair_clock_eq_raw_cases
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (i : Fin n) {a s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) :
    let r := base+(n-i.succ.val)
    let d := f (r+1)-f r
    let p := rightmostLineEnsembleGeodesic f base n hst
    let x := p i.castSucc.castSucc
    let y := p i.succ.succ
    let M := pitmanRunningMaximum d a
    rightmostLineEnsembleGeodesic (lineEnsembleTropicalPitmanPair f r a) base n hst i.castSucc.succ =
      if M x < M y then sInf {b | b ∈ Icc x y ∧ M x < M b} else pitmanRightmostGapClock d x y := by
  intro r d p x y M
  let g := lineEnsembleTropicalPitmanPair f r a
  let D := g (r+1)-g r
  let R : C(ℝ,ℝ) := ⟨fun u ↦ 2*M u-d u,
    ((continuous_pitmanRunningMaximum d a).const_mul 2).sub d.continuous⟩
  have hp := (isGreatest_rightmostLineEnsembleGeodesic f base n hst).1
  have hxy : x ≤ y := hp.1.1 (by change i.val ≤ i.val+1+1; omega)
  have hax : a ≤ x := has.trans (hp.1.2.1.symm.trans_le (hp.1.1 (Fin.zero_le _)))
  have hD : D = -R := by
    ext u
    change g (r+1) u-g r u = -(2*pitmanRunningMaximum d a u-d u)
    simp only [g,lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,ite_true,
      Nat.succ_ne_self,ite_false,d,sub_apply]
    ring
  obtain ⟨v,hv,he⟩ := rightmostLineEnsembleGeodesic_tropicalPitmanPair_update f base n i has hst
  change IsGreatest {w ∈ Icc x y | D w = pitmanRunningMaximum D x y} v at hv
  change rightmostLineEnsembleGeodesic g base n hst = Function.update p i.castSucc.succ v at he
  change rightmostLineEnsembleGeodesic g base n hst i.castSucc.succ = _
  have hClock := isGreatest_pitmanRightmostGapClock D hxy
  have hv' : v = pitmanRightmostGapClock D x y := le_antisymm (hClock.2 hv.1) (hv.2 hClock.1)
  rw [he,Function.update_self,hv',hD]
  by_cases hRise : M x < M y
  · rw [ite_eq_left hRise]
    exact pitmanRightmostGapClock_eq_sInf_runningMaximum_upcrossing d hax hxy hRise
  · rw [ite_eq_right hRise]
    have hFrozen : M y = M x := le_antisymm (le_of_not_gt hRise) (pitmanRunningMaximum_mono d hax hxy)
    exact pitmanRightmostGapClock_eq_raw_of_terminalFrozen d hax hxy hFrozen

end HalfSpaceKPZ.Polymer
