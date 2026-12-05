module

public import HalfSpaceKPZ.Polymer.LineEnsembleCrossingRestriction
public import HalfSpaceKPZ.Polymer.LineEnsembleAffineRescaling

/-! # Detecting a rank crossing by a linear tilt of the upper block -/

noncomputable section

public section

open MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Only the ranks accessible to the paths affect a finite last-passage
value. -/
theorem lineEnsembleLastPassage_congr_active_ranks
    (f g : ℕ → C(ℝ,ℝ)) (base k : ℕ) {s t : ℝ} (hst : s ≤ t)
    (he : ∀ i ∈ Icc base (base+k), ∀ u ∈ Icc s t, f i u = g i u) :
    lineEnsembleLastPassage f base k s t = lineEnsembleLastPassage g base k s t := by
  rw [lineEnsembleLastPassage_eq_sSup f base k hst,lineEnsembleLastPassage_eq_sSup g base k hst]
  congr 1
  apply image_congr
  intro p hp
  have hP (j : Fin (k+2)) : p j ∈ Icc s t :=
    ⟨hp.2.1 ▸ hp.1 (Fin.zero_le _),hp.2.2 ▸ hp.1 (Fin.le_last _)⟩
  unfold lineEnsemblePathWeight
  apply Finset.sum_congr rfl
  intro j _
  have hi : base+(k-j.val) ∈ Icc base (base+k) :=
    ⟨by omega, by omega⟩
  rw [he _ hi _ (hP _),he _ hi _ (hP _)]

/-- Add a common linear time slope to the curves through rank `r`. -/
@[expose] def lineEnsembleUpperRankTilt (f : ℕ → C(ℝ,ℝ)) (r : ℕ) (θ : ℝ) : ℕ → C(ℝ,ℝ) :=
  fun i ↦ if i ≤ r then lineEnsembleAffineRescale f 0 1 1 θ (fun _ ↦ 0) i else f i

/-- The line-cut expression for an upper-block tilt differs from the
ordinary cut expression by the slope times the top-block duration. -/
theorem lineEnsembleLineCut_upperRankTilt_eq
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (θ : ℝ) {s u t : ℝ} (hu : u ∈ Icc s t) :
    let g := lineEnsembleUpperRankTilt f (base+k) θ
    lineEnsembleLastPassage g (base+(k+1)) l s u + lineEnsembleLastPassage g base k u t =
      (lineEnsembleLastPassage f (base+(k+1)) l s u + lineEnsembleLastPassage f base k u t) +
        θ*(t-u) := by
  intro g
  have hLo : lineEnsembleLastPassage g (base+k+1) l s u =
      lineEnsembleLastPassage f (base+k+1) l s u := by
    apply lineEnsembleLastPassage_congr_active_ranks _ _ _ _ hu.1
    intro i hi v _
    have hn : ¬ i ≤ base+k := by have := hi.1; omega
    simp [g, lineEnsembleUpperRankTilt, hn]
  have hHi : lineEnsembleLastPassage g base k u t =
      lineEnsembleLastPassage f base k u t + θ*(t-u) := by
    have he := lineEnsembleLastPassage_congr_active_ranks g
      (lineEnsembleAffineRescale f 0 1 1 θ (fun _ ↦ 0)) base k hu.2
      (fun i hi _ _ ↦ by simp [g, lineEnsembleUpperRankTilt, hi.2])
    rw [he, lineEnsembleLastPassage_affineRescale _ _ zero_lt_one zero_le_one _ _ _ _ hu.2]
    simp
  rw [← Nat.add_assoc, hLo, hHi, ← add_assoc]

/-- Evaluating a tilted optimization on any unperturbed maximizer pays
exactly the tilt rate times the duration spent in the top block. -/
theorem lineEnsembleLastPassage_tilt_ge_of_maximizingClock
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (θ : ℝ) {s t : ℝ} (hst : s ≤ t)
    {p : Fin (k+1+l+2) → ℝ} (hp : p ∈ lineEnsembleGeodesicSet f base (k+1+l) s t) :
    lineEnsembleLastPassage f base (k+1+l) s t +
        θ*(t-lineEnsembleReverseJumpTimes (k+1+l) p (k+1)) ≤
      lineEnsembleLastPassage (lineEnsembleUpperRankTilt f (base+k) θ) base (k+1+l) s t := by
  let g := lineEnsembleUpperRankTilt f (base+k) θ
  let u := p ⟨l+1,by omega⟩
  have hU : lineEnsembleReverseJumpTimes (k+1+l) p (k+1) = u := by
    unfold lineEnsembleReverseJumpTimes
    exact congrArg p (Fin.ext (by simp; omega))
  obtain ⟨hu,hCut⟩ := lineEnsembleLastPassage_eq_lineCut_of_maximizingClock f base k l hst hp
  change u ∈ Icc s t at hu
  change lineEnsembleLastPassage f base (k+1+l) s t =
    lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u t at hCut
  have h := (lineEnsembleLastPassage_lineCut g base k l hst).2 u hu
  rw [lineEnsembleLineCut_upperRankTilt_eq f base k l θ hu] at h
  rw [hU,hCut]
  change _ ≤ lineEnsembleLastPassage g base (k+1+l) s t
  simpa only [Nat.add_assoc] using h

/-- If a rightmost maximizer enters after the cut, penalizing time in
the top block can decrease the last-passage value by at most the short
post-cut duration times the penalty. -/
theorem measure_lateRankCrossing_le_penaltyDrop
    (μ : Measure (ℕ → C(ℝ,ℝ))) (base k l : ℕ) {s t c θ : ℝ} (hst : s ≤ t) (hθ : 0 < θ) :
    μ {f | c < lineEnsembleReverseJumpTimes (k+1+l)
        (rightmostLineEnsembleGeodesic f base (k+1+l) hst) (k+1)} ≤
      μ {f | lineEnsembleLastPassage f base (k+1+l) s t -
          lineEnsembleLastPassage (lineEnsembleUpperRankTilt f (base+k) (-θ)) base (k+1+l) s t <
        θ*(t-c)} := by
  apply measure_mono
  intro f hf
  let p := rightmostLineEnsembleGeodesic f base (k+1+l) hst
  change c < lineEnsembleReverseJumpTimes (k+1+l) p (k+1) at hf
  have hP := lineEnsembleLastPassage_tilt_ge_of_maximizingClock f base k l (-θ) hst
    (isGreatest_rightmostLineEnsembleGeodesic f base (k+1+l) hst).1
  have h' := mul_lt_mul_of_pos_left (sub_lt_sub_left hf t) hθ
  change lineEnsembleLastPassage f base (k+1+l) s t -
    lineEnsembleLastPassage (lineEnsembleUpperRankTilt f (base+k) (-θ)) base (k+1+l) s t < θ*(t-c)
  linarith only [hP,h']

end HalfSpaceKPZ.Polymer
