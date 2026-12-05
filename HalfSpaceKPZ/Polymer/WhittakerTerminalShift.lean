module

public import HalfSpaceKPZ.Polymer.WhittakerTerminalBranching
import Mathlib.MeasureTheory.Function.JacobianOneDim
import HalfSpaceKPZ.Polymer.WhittakerHalfSquareComplex

/-! # Translation of the last positive Baxter output coordinate -/

noncomputable section

public section

open Filter MeasureTheory Finset Real Set

namespace HalfSpaceKPZ.Polymer

/-- An additive shift of the last positive output of a Baxter link
creates exactly the missing reciprocal terminal potential on its input. -/
theorem whittakerBaxter_shift_terminal_output {n : ℕ} (p : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ℝ) (u : Fin (n+1) → ℝ) (w : Fin (n+2) → ℝ) :
    let s := r+exp h
    let z := Fin.snoc (α := fun _ ↦ ℝ) u h
    let z' := Fin.snoc (α := fun _ ↦ ℝ) u (log s)
    Complex.exp (p*((h-log s:ℝ):ℂ))*
        whittakerBaxterKernel p (whittakerLogCoordinates w) (whittakerLogCoordinates z') =
      whittakerTerminalLaplace r (whittakerLogCoordinates w)*
        whittakerBaxterKernel p (whittakerLogCoordinates w) (whittakerLogCoordinates z) := by
  intro s z z'
  have hs : 0 < s := add_pos_of_nonneg_of_pos hr (exp_pos _)
  have hDirect : (∑ i : Fin (n+2), exp (z' i)/exp (w i)) =
      (∑ i : Fin (n+2), exp (z i)/exp (w i))+r/exp (w (Fin.last (n+1))) := by
    rw [Fin.sum_univ_castSucc (fun i : Fin (n+2) ↦ exp (z' i)/exp (w i)),
      Fin.sum_univ_castSucc (fun i : Fin (n+2) ↦ exp (z i)/exp (w i))]
    simp only [z,z',Fin.snoc_castSucc,Fin.snoc_last,exp_log hs,s,add_div]
    ring
  have hPrev (i : Fin (n+2)) : z' (previousIndex i) = z (previousIndex i) := by
    have hn : previousIndex i ≠ Fin.last (n+1) := by
      intro he
      have hval := congrArg Fin.val he
      simp only [previousIndex,Fin.val_last] at hval
      have hi := i.isLt
      omega
    let P (j : Fin (n+2)) := j ≠ Fin.last (n+1) → z' j = z j
    have hEq : ∀ j : Fin (n+2), P j := by
      intro j
      refine Fin.lastCases (fun hj ↦ (hj rfl).elim) (fun k _ ↦ ?_) j
      simp only [z,z',Fin.snoc_castSucc]
    exact hEq _ hn
  have hChar : (∑ i : Fin (n+2), z' i) = (∑ i : Fin (n+2), z i)+log s-h := by
    rw [Fin.sum_univ_castSucc z',Fin.sum_univ_castSucc z]
    simp only [z,z',Fin.snoc_castSucc,Fin.snoc_last]
    ring
  simp only [whittakerBaxterKernel,whittakerTerminalLaplace,whittakerLogCoordinates,Real.log_exp,
    Finset.sum_add_distrib,hDirect,hPrev,hChar,← Complex.exp_add]
  congr 1
  push_cast
  ring

end HalfSpaceKPZ.Polymer
