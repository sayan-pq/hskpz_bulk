module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteInsertion
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Restart of a finite-initial-state geometric insertion -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

/-- Shift the time origin and use the starting value before it. -/
@[expose] def oyGiventalShiftDriver (a : ℝ) (p : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  p.comp ⟨fun u ↦ a+max 0 u,continuous_const.add (continuous_const.max continuous_id)⟩

theorem oyGiventalShiftDriver_apply (a : ℝ) (p : C(ℝ,ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    oyGiventalShiftDriver a p u = p (a+u) := by
  change p (a+max 0 u) = _
  rw [max_eq_right hu]

/-- Finite geometric insertion can be run from an intermediate row and
its remaining input paths, with no dependence on the previous path. -/
theorem oyGiventalFiniteInsertion_restart (n : ℕ) (x : Fin (n+1) → ℝ)
    (y : Fin n → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (i : Fin (n+1)) :
    let W := oyGiventalFiniteInsertion n x y w
    W i (a+t) = oyGiventalFiniteInsertion n (fun j ↦ W j a)
      (fun j ↦ oyGiventalShiftDriver a (y j)) (oyGiventalShiftDriver a w) i t := by
  let W := oyGiventalFiniteInsertion n x y w
  let V (j : Fin (n+1)) := oyGiventalShiftDriver a (W j)
  let Y (j : Fin n) := oyGiventalShiftDriver a (y j)
  let d := oyGiventalShiftDriver a w
  let v := Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) w y
  let v' := Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) d Y
  have hv (j : Fin (n+1)) {s : ℝ} (hs : 0 ≤ s) : v' j s = v j (a+s) := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact oyGiventalShiftDriver_apply a w hs
    · exact oyGiventalShiftDriver_apply a (y j) hs
  change W i (a+t) = oyGiventalFiniteInsertion n (fun j ↦ W j a) Y d i t
  refine (oyGiventalShiftDriver_apply a (W i) ht).symm.trans ?_
  apply oyGiventalFiniteInsertion_unique n _ Y d V _ t ht i
  intro u hu j
  let A (k : Fin n) (s : ℝ) := oyGiventalEdgeA (fun l ↦ W l s) (fun l ↦ y l s) k
  let D (s : ℝ) (k : Fin n) := ∫ r in 0..s, A k r
  let E (k : Fin n) := ∫ r in 0..u, oyGiventalEdgeA (fun l ↦ V l r) (fun l ↦ Y l r) k
  have hE (k : Fin n) : E k = D (a+u) k-D a k := by
    have hA : Continuous (A k) := continuous_exp.comp ((y k).continuous.sub (W k.castSucc).continuous)
    unfold E D
    calc
      _ = ∫ r in 0..u, A k (a+r) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hu] at hr
        change exp (oyGiventalShiftDriver a (y k) r-oyGiventalShiftDriver a (W k.castSucc) r) =
          exp (y k (a+r)-W k.castSucc (a+r))
        rw [oyGiventalShiftDriver_apply a (y k) hr.1,oyGiventalShiftDriver_apply a (W k.castSucc) hr.1]
      _ = ∫ r in a..a+u, A k r := by
        simpa only [zero_add,add_comm a] using
          (intervalIntegral.integral_comp_add_right (a := 0) (b := u) (A k) a)
      _ = _ := by
        exact eq_sub_of_add_eq (add_comm _ _ |>.trans (intervalIntegral.integral_add_adjacent_intervals
          (hA.intervalIntegrable 0 a) (hA.intervalIntegrable a (a+u))))
  have hNow := oyGiventalFiniteInsertion_path_eq n x y w (add_nonneg ha hu) j
  have hBefore := oyGiventalFiniteInsertion_path_eq n x y w ha j
  change W j (a+u) = x j+(v j (a+u)-v j 0)+Fin.snoc (α := fun _ ↦ ℝ) (D (a+u)) 0 j-
      Fin.cons (α := fun _ ↦ ℝ) 0 (D (a+u)) j at hNow
  change W j a = x j+(v j a-v j 0)+Fin.snoc (α := fun _ ↦ ℝ) (D a) 0 j-
      Fin.cons (α := fun _ ↦ ℝ) 0 (D a) j at hBefore
  change V j u = W j a+(v' j u-v' j 0)+Fin.snoc (α := fun _ ↦ ℝ) E 0 j-
      Fin.cons (α := fun _ ↦ ℝ) 0 E j
  have hSnoc : Fin.snoc (α := fun _ ↦ ℝ) E 0 j =
      Fin.snoc (α := fun _ ↦ ℝ) (D (a+u)) 0 j-Fin.snoc (α := fun _ ↦ ℝ) (D a) 0 j := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Fin.snoc_last,sub_self]
    · simpa only [Fin.snoc_castSucc] using hE k
  have hCons : Fin.cons (α := fun _ ↦ ℝ) 0 E j =
      Fin.cons (α := fun _ ↦ ℝ) 0 (D (a+u)) j-Fin.cons (α := fun _ ↦ ℝ) 0 (D a) j := by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [Fin.cons_zero,sub_self]
    · simpa only [Fin.cons_succ] using hE k
  rw [show V j u = W j (a+u) from oyGiventalShiftDriver_apply a (W j) hu,hv j hu,hv j le_rfl,add_zero,hSnoc,hCons]
  linarith

end HalfSpaceKPZ.Polymer
