module

public import HalfSpaceKPZ.Polymer.LineEnsembleInfiniteGeodesic
public import HalfSpaceKPZ.Polymer.LineEnsembleRightmostGeodesic

/-! # A suffix of a rightmost optimizer is rightmost at its own pins -/

public section

open Set

namespace HalfSpaceKPZ.Polymer

private theorem isGreatest_lineEnsembleGeodesicSet_tail (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} {q : Fin (k+3) → ℝ}
    (hq : IsGreatest (lineEnsembleGeodesicSet f base (k+1) s t) q) :
    IsGreatest (lineEnsembleGeodesicSet f base k (q (Fin.succ 0)) t) (Fin.tail q) := by
  have hTail := lineEnsembleLastPassage_tail_maximizes f base k hq.1.1 hq.1.2
  refine ⟨⟨lineEnsembleJumpTimes_tail_mem hq.1.1, hTail⟩, ?_⟩
  intro v hv i
  let p := Fin.cons (α := fun _ ↦ ℝ) (q 0) v
  have hp₀ : p 0 = q 0 := Fin.cons_zero _ _
  have hpS (j : Fin (k+2)) : p j.succ = v j := Fin.cons_succ _ _ _
  have hpTail : Fin.tail p = v := by funext j; exact hpS j
  have hp₁ : p (Fin.succ 0) = q (Fin.succ 0) := (hpS 0).trans hv.1.2.1
  have hpEnd : p (Fin.last (k+2)) = t := by
    rw [← Fin.succ_last, hpS, hv.1.2.2]
  have hpMono : Monotone p := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j =>
        rw [hp₀, hpS]
        have hStart := hq.1.1.1 (Fin.zero_le (Fin.succ 0 : Fin (k+3)))
        exact hStart.trans ((hv.1.2.1.symm).trans_le (hv.1.1 (Fin.zero_le j)))
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j => rw [hpS, hpS]; exact hv.1.1 (Fin.succ_le_succ_iff.mp hij)
  have hpMax : lineEnsemblePathWeight f base (k+1) p = lineEnsemblePathWeight f base (k+1) q := by
    rw [lineEnsemblePathWeight_succ, lineEnsemblePathWeight_succ, hp₁, hp₀, hpTail, ← hTail, hv.2]
  have hp : p ∈ lineEnsembleGeodesicSet f base (k+1) s t :=
    ⟨⟨hpMono, hp₀.trans hq.1.1.2.1, hpEnd⟩, hq.1.2.trans hpMax.symm⟩
  exact (hpS i).symm.le.trans (hq.2 hp i.succ)

/-- Cutting at the entrance to any rank preserves the rightmost choice. -/
theorem isGreatest_lineEnsembleGeodesicSet_suffix (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s t : ℝ} {q : Fin (k+l+2) → ℝ}
    (hq : IsGreatest (lineEnsembleGeodesicSet f base (k+l) s t) q) :
    let u := lineEnsembleSuffixJumpTimes k l q
    IsGreatest (lineEnsembleGeodesicSet f base k (u 0) t) u := by
  induction l generalizing s with
  | zero =>
    have he : lineEnsembleSuffixJumpTimes k 0 q = q := by
      funext i
      exact congrArg q (Fin.ext (Nat.zero_add _))
    simpa only [he,hq.1.1.2.1, Nat.add_zero] using hq
  | succ l ih =>
    have hTail := ih (isGreatest_lineEnsembleGeodesicSet_tail f base (k+l) hq)
    have he : lineEnsembleSuffixJumpTimes k l (Fin.tail q) = lineEnsembleSuffixJumpTimes k (l+1) q := by
      funext i
      apply congrArg q
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    simpa only [he] using hTail

private theorem rightmost_suffix_reverse_clock_eq (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s t : ℝ} (hst : s ≤ t) (r : ℕ) (hr : r ≤ k+1) :
    let q := rightmostLineEnsembleGeodesic f base (k+l) hst
    let v := lineEnsembleReverseJumpTimes (k+l) q (k+1)
    ∃ hvt : v ≤ t,
      lineEnsembleReverseJumpTimes k (rightmostLineEnsembleGeodesic f base k hvt) r =
        lineEnsembleReverseJumpTimes (k+l) q r := by
  let q := rightmostLineEnsembleGeodesic f base (k+l) hst
  let u := lineEnsembleSuffixJumpTimes k l q
  have hG := isGreatest_lineEnsembleGeodesicSet_suffix f base k l
    (isGreatest_rightmostLineEnsembleGeodesic f base (k+l) hst)
  have hStart : u 0 = lineEnsembleReverseJumpTimes (k+l) q (k+1) := by
    apply congrArg q
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hut : u 0 ≤ t := hG.1.1.2.2 ▸ hG.1.1.1 (Fin.zero_le _)
  refine ⟨hStart.symm.trans_le hut, ?_⟩
  have hEq (v : ℝ) (hv : u 0 = v) (hvt : v ≤ t) :
      rightmostLineEnsembleGeodesic f base k hvt = u := by
    subst v
    exact (hG.unique (isGreatest_rightmostLineEnsembleGeodesic f base k hvt)).symm
  rw [hEq _ hStart]
  apply congrArg q
  apply Fin.ext
  change l+(k+1-r) = k+l+1-r
  omega

/-- When a deeper rightmost path enters rank `k` before a specified
source on that rank, its remaining clocks precede the comparison clocks. -/
theorem lineEnsembleReverseJumpTimes_rightmost_le_of_entrance_le (f : ℕ → C(ℝ,ℝ))
    (base k l : ℕ) {s a t : ℝ} (hst : s ≤ t) (hat : a ≤ t)
    (h : lineEnsembleReverseJumpTimes (k+l) (rightmostLineEnsembleGeodesic f base (k+l) hst) (k+1) ≤ a)
    (r : ℕ) (hr : r ≤ k+1) :
    lineEnsembleReverseJumpTimes (k+l) (rightmostLineEnsembleGeodesic f base (k+l) hst) r ≤
      lineEnsembleReverseJumpTimes k (rightmostLineEnsembleGeodesic f base k hat) r := by
  obtain ⟨hvt,hv⟩ := rightmost_suffix_reverse_clock_eq f base k l hst r hr
  rw [← hv]
  exact (rightmostLineEnsembleGeodesic_mono_endpoints f base k hvt hat h le_rfl) _

/-- When a deeper rightmost path enters rank `k` after a specified
source on that rank, its remaining clocks follow the comparison clocks. -/
theorem lineEnsembleReverseJumpTimes_le_rightmost_of_le_entrance (f : ℕ → C(ℝ,ℝ))
    (base k l : ℕ) {s a t : ℝ} (hst : s ≤ t) (hat : a ≤ t)
    (h : a ≤ lineEnsembleReverseJumpTimes (k+l) (rightmostLineEnsembleGeodesic f base (k+l) hst) (k+1))
    (r : ℕ) (hr : r ≤ k+1) :
    lineEnsembleReverseJumpTimes k (rightmostLineEnsembleGeodesic f base k hat) r ≤
      lineEnsembleReverseJumpTimes (k+l) (rightmostLineEnsembleGeodesic f base (k+l) hst) r := by
  obtain ⟨hvt,hv⟩ := rightmost_suffix_reverse_clock_eq f base k l hst r hr
  rw [← hv]
  exact (rightmostLineEnsembleGeodesic_mono_endpoints f base k hat hvt h le_rfl) _

end HalfSpaceKPZ.Polymer
