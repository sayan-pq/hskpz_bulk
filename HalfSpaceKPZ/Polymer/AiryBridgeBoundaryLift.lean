module

public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Raising the bridge endpoints in DV Lemma 7.3 -/

noncomputable section
public section

namespace HalfSpaceKPZ.Polymer

/-- Starting with a prescribed wall height, raise endpoints from bottom
to top to create a minimum spacing. Input index zero is reserved for the wall. -/
@[expose] def bridgeLiftEndpoints (wall gap : ℝ) (pins : ℕ → ℝ) : ℕ → ℝ
  | 0 => wall
  | r+1 => max (bridgeLiftEndpoints wall gap pins r+gap) (pins (r+1))

theorem bridgeLiftEndpoints_le_succ_sub_gap (wall gap : ℝ) (pins : ℕ → ℝ) (r : ℕ) :
    bridgeLiftEndpoints wall gap pins r+gap ≤ bridgeLiftEndpoints wall gap pins (r+1) :=
  le_max_left _ _

/-- Every step in the lifted pin list adds at least the specified gap. -/
theorem bridgeLiftEndpoints_add_mul_le (wall gap : ℝ) (pins : ℕ → ℝ) (r d : ℕ) :
    bridgeLiftEndpoints wall gap pins r+(d:ℝ)*gap ≤ bridgeLiftEndpoints wall gap pins (r+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,Nat.add_succ,add_mul,one_mul,← add_assoc]
    exact (add_le_add_left ih _).trans (bridgeLiftEndpoints_le_succ_sub_gap wall gap pins _)

theorem le_bridgeLiftEndpoints {wall gap : ℝ} {pins : ℕ → ℝ} {r : ℕ} (hr : 0 < r) :
    pins r ≤ bridgeLiftEndpoints wall gap pins r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact le_max_right _ _

private theorem bridgeLiftEndpoints_eq_of_no_contact {wall gap : ℝ} {pins : ℕ → ℝ} (j r : ℕ)
    (h : ∀ i, j < i → i ≤ j+r → bridgeLiftEndpoints wall gap pins i ≠ pins i) :
    bridgeLiftEndpoints wall gap pins (j+r) = bridgeLiftEndpoints wall gap pins j+(r:ℝ)*gap := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ,bridgeLiftEndpoints]
    have hStep : pins (j+r+1) ≤ bridgeLiftEndpoints wall gap pins (j+r)+gap := by
      by_contra! hlt
      exact h (j+r+1) (by omega) (by omega) (max_eq_right hlt.le)
    rw [max_eq_left hStep,ih (fun i hi hu ↦ h i hi (by omega)),Nat.cast_succ]
    ring

/-- If some original endpoint lies above the height obtained by stepping
from the wall alone, the lift has touched an original endpoint by that index. -/
theorem exists_bridgeLiftEndpoints_contact {wall gap : ℝ} {pins : ℕ → ℝ} {a : ℕ}
    (ha : 0 < a) (h : wall+(a:ℝ)*gap ≤ pins a) :
    ∃ j, 0 < j ∧ j ≤ a ∧ bridgeLiftEndpoints wall gap pins j = pins j := by
  by_contra! hNo
  have hLift := bridgeLiftEndpoints_eq_of_no_contact (wall := wall) (gap := gap) (pins := pins) 0 a
    (by simpa only [Nat.zero_add] using hNo)
  simp only [Nat.zero_add,bridgeLiftEndpoints] at hLift
  exact hNo a ha le_rfl ((hLift.trans_le h).antisymm (le_bridgeLiftEndpoints ha))

/-- A run of raised endpoints after a contact forces a run of close gaps
in the original endpoint list. The indices here increase from bottom to top. -/
theorem bridgeLiftEndpoints_close_gaps_of_no_contact {wall gap : ℝ} {pins : ℕ → ℝ}
    (hGap : 0 ≤ gap) (hPins : Monotone pins) {j m : ℕ}
    (hContact : bridgeLiftEndpoints wall gap pins j = pins j)
    (hNo : ∀ i, j < i → i ≤ j+m → bridgeLiftEndpoints wall gap pins i ≠ pins i) :
    ∀ r, j ≤ r → r < j+m → pins (r+1)-pins r ≤ (m:ℝ)*gap := by
  intro r hjr hr
  have h := bridgeLiftEndpoints_eq_of_no_contact (wall := wall) (gap := gap) (pins := pins) j (r+1-j)
    (fun i hi hi' ↦ hNo i hi (by omega))
  rw [Nat.add_sub_of_le (show j ≤ r+1 by omega),hContact] at h
  have hLen : ((r+1-j:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast (show r+1-j ≤ m by omega)
  have hUp : pins (r+1) ≤ pins j+(m:ℝ)*gap :=
    (le_bridgeLiftEndpoints (by omega)).trans (h.trans_le (add_le_add_right
      (mul_le_mul_of_nonneg_right hLen hGap) _))
  linarith only [hUp,hPins hjr]

/-- On the no-large-component event, the lifted endpoint at a cut moves up
by at most the allowed component length times the prescribed spacing.
The hypotheses can be checked from the graph at either endpoint of a slab. -/
theorem bridgeLiftEndpoints_le_of_no_close_run {wall gap δ : ℝ} {pins : ℕ → ℝ}
    {a i m : ℕ} (ha : 0 < a) (hai : a ≤ i) (hGap : 0 ≤ gap) (hPins : Monotone pins)
    (hAnchor : wall+(a:ℝ)*gap ≤ pins a) (hδ : (m:ℝ)*gap ≤ δ)
    (hNoRun : ∀ j, 0 < j → j+m ≤ i → ∃ r, j ≤ r ∧ r < j+m ∧ δ < pins (r+1)-pins r) :
    bridgeLiftEndpoints wall gap pins i ≤ pins i+(m:ℝ)*gap := by
  classical
  obtain ⟨j,hj,hja,hContact⟩ := exists_bridgeLiftEndpoints_contact ha hAnchor
  let P (j : ℕ) := 0 < j ∧ bridgeLiftEndpoints wall gap pins j = pins j
  let l := Nat.findGreatest P i
  have hl : l ≤ i := Nat.findGreatest_le i
  have hP : P l := Nat.findGreatest_spec (hja.trans hai) ⟨hj,hContact⟩
  have hNo (s : ℕ) (hls : l < s) (hsi : s ≤ i) : bridgeLiftEndpoints wall gap pins s ≠ pins s := by
    intro hs
    exact hls.not_ge (Nat.le_findGreatest hsi ⟨by omega,hs⟩)
  have hLen : i-l < m := by
    by_contra! h
    have hli : l+m ≤ i := by dsimp only [l] at *; omega
    obtain ⟨r,hr,hri,hLarge⟩ := hNoRun l hP.1 hli
    have hSmall := bridgeLiftEndpoints_close_gaps_of_no_contact hGap hPins hP.2
      (fun s hs ht ↦ hNo s hs (ht.trans hli)) r hr hri
    exact hLarge.not_ge (hSmall.trans hδ)
  have he := bridgeLiftEndpoints_eq_of_no_contact (wall := wall) (gap := gap) (pins := pins) l (i-l)
    (fun s hs ht ↦ hNo s hs (by rwa [Nat.add_sub_of_le hl] at ht))
  rw [Nat.add_sub_of_le hl,hP.2] at he
  exact he.trans_le (add_le_add (hPins hl) (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hLen.le) hGap))

/-- The lifted endpoint stays below a cut pin by three gap thresholds
when the unlifted cut gap is at least four thresholds. -/
theorem bridgeLiftEndpoints_le_cut_sub_three {wall gap δ : ℝ} {pins : ℕ → ℝ}
    {a i m : ℕ} (ha : 0 < a) (hai : a ≤ i) (hGap : 0 ≤ gap) (hPins : Monotone pins)
    (hAnchor : wall+(a:ℝ)*gap ≤ pins a) (hδ : (m:ℝ)*gap ≤ δ)
    (hNoRun : ∀ j, 0 < j → j+m ≤ i → ∃ r, j ≤ r ∧ r < j+m ∧ δ < pins (r+1)-pins r)
    (hCut : 4*δ ≤ pins (i+1)-pins i) :
    bridgeLiftEndpoints wall gap pins i ≤ pins (i+1)-3*δ := by
  have h := bridgeLiftEndpoints_le_of_no_close_run ha hai hGap hPins hAnchor hδ hNoRun
  linarith only [h,hδ,hCut]

end HalfSpaceKPZ.Polymer
