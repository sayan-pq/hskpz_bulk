module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassage

/-! # Comparing jumps on a selected rank block -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- The vertical gap paid at the chronological transition indexed by `i`. -/
@[expose] def lineEnsembleClockGap (f : ℕ → C(ℝ,ℝ)) (base n : ℕ)
    (p : Fin (n+2) → ℝ) (i : Fin n) : ℝ :=
  let u := p i.castSucc.succ
  f (base+(n-i.succ.val)) u-f (base+(n-i.val)) u

/-- Path weight equals the terminal minus initial heights, less the sum
of the gaps paid at its jump clocks. -/
theorem lineEnsemblePathWeight_eq_sub_clockGaps
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) {s t : ℝ} {p : Fin (n+2) → ℝ}
    (hp : p ∈ lineEnsembleJumpTimes n s t) :
    lineEnsemblePathWeight f base n p =
      f base t-f (base+n) s-∑ i : Fin n, lineEnsembleClockGap f base n p i := by
  let A (j : Fin (n+1)) := f (base+(n-j.val)) (p j.succ)
  let B (j : Fin (n+1)) := f (base+(n-j.val)) (p j.castSucc)
  change (∑ j, (A j-B j)) = _
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc A,Fin.sum_univ_succ B]
  have eA : A (Fin.last n) = f base t := by simp [A,hp.2.2]
  have eB : B 0 = f (base+n) s := by simp [B,hp.2.1]
  rw [eA,eB]
  have e (j : Fin n) : B j.succ-A j.castSucc = lineEnsembleClockGap f base n p j := by
    simp only [lineEnsembleClockGap,A,B,Fin.val_castSucc]
    congr 2
  simp_rw [← e]
  rw [Finset.sum_sub_distrib]
  ring

/-- Changing clocks only inside a selected finite set of jumps changes
the total weight by precisely the difference of their gap charges. -/
theorem lineEnsemblePathWeight_sub_eq_clockGapSurgery
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (J : Finset (Fin n)) {s t : ℝ}
    {p q : Fin (n+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes n s t)
    (hq : q ∈ lineEnsembleJumpTimes n s t)
    (hJ : ∀ j ∉ J, p j.castSucc.succ = q j.castSucc.succ) :
    lineEnsemblePathWeight f base n q-lineEnsemblePathWeight f base n p =
      ∑ j ∈ J, (lineEnsembleClockGap f base n p j-lineEnsembleClockGap f base n q j) := by
  rw [lineEnsemblePathWeight_eq_sub_clockGaps f base n hq,lineEnsemblePathWeight_eq_sub_clockGaps f base n hp]
  have e : (∑ j : Fin n, (lineEnsembleClockGap f base n p j-lineEnsembleClockGap f base n q j)) =
      ∑ j ∈ J, (lineEnsembleClockGap f base n p j-lineEnsembleClockGap f base n q j) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    unfold lineEnsembleClockGap
    rw [hJ j hj,sub_self]
  rw [← e,Finset.sum_sub_distrib]
  ring

/-- Any admissible surgery at the selected jumps of a maximizing path
must pay at least the original sum of gaps on those jumps. -/
theorem sum_clockGaps_le_of_maximizer_surgery
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (J : Finset (Fin n)) {s t : ℝ}
    {p q : Fin (n+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes n s t)
    (hq : q ∈ lineEnsembleJumpTimes n s t)
    (hMax : lineEnsemblePathWeight f base n p = lineEnsembleLastPassage f base n s t)
    (hJ : ∀ j ∉ J, p j.castSucc.succ = q j.castSucc.succ) :
    (∑ j ∈ J, lineEnsembleClockGap f base n p j) ≤
      ∑ j ∈ J, lineEnsembleClockGap f base n q j := by
  have h := lineEnsemblePathWeight_sub_eq_clockGapSurgery f base n J hp hq hJ
  rw [Finset.sum_sub_distrib] at h
  have h' := lineEnsemblePathWeight_le_lastPassage f base n hq
  rw [← hMax] at h'
  linarith only [h,h']

end HalfSpaceKPZ.Polymer
