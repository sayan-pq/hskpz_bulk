module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeActionTransport

/-! # The exact left-link and Toda energy telescope under arbitrary-width insertion -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The local left link at any nonfinal pair absorbs the corresponding
lower Toda action and produces the adjacent upper Toda action. -/
theorem oyGiventalFiniteInsertion_adjacentLinkAction
    (b : ℝ) (d y z : C(ℝ,ℝ)) (T : ℝ≥0) :
    let L := finiteInsertionCorrection d y
    let u := d+L
    let D := finiteInsertionDriver b (y-L)
    let v := D+finiteInsertionCorrection D z
    exp (b-y 0)+oyGiventalPairAction T y z =
      exp (v T-y T)+oyGiventalPairAction T u v := by
  intro L u D v
  have hD (s : ℝ) : D s = b+y s-y 0-L s := by
    unfold D
    rw [finiteInsertionDriver_apply]
    simp only [sub_apply,L,finiteInsertionCorrection_zero,sub_zero]
    ring
  have h := oyGiventalRankThree_leftLinkAction b d y z T.coe_nonneg
  dsimp only at h
  simp only [oyGiventalPairAction,v,u,add_apply,finiteInsertionCorrection_apply,hD,L]
  exact h

/-- At any width, geometric insertion turns the sum of the initial
left-link and lower Toda energies into the terminal left-link and
upper Toda energies. -/
theorem oyGiventalFiniteInsertion_leftEnergy (n : ℕ) (T : ℝ≥0)
    (x : Fin (n+2) → ℝ) (y : Fin (n+1) → C(ℝ,ℝ)) (d : C(ℝ,ℝ)) :
    let W := oyGiventalFiniteInsertion (n+1) x y d
    (∑ i : Fin (n+1), exp (x i.succ-y i 0)) +
      (∑ i : Fin n, oyGiventalPairAction T (y i.castSucc) (y i.succ)) =
      ∑ i : Fin (n+1), (exp (W i.succ T-y i T)+
        oyGiventalPairAction T (W i.castSucc) (W i.succ)) := by
  induction n generalizing d with
  | zero =>
    intro W
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    have hL := Fin.sum_univ_one (fun i : Fin 1 ↦ exp (x i.succ-y i 0))
    have hR := Fin.sum_univ_one (fun i : Fin 1 ↦ exp (W i.succ T-y i T)+
      oyGiventalPairAction T (W i.castSucc) (W i.succ))
    rw [hL,hR]
    let D := finiteInsertionDriver (x 0) d
    let L := finiteInsertionCorrection D (y 0)
    have h₀ : W 0 = D+L := by
      ext s
      exact oyGiventalFiniteInsertion_apply_head 0 x y d s
    have h₁ : W 1 = finiteInsertionDriver (x 1) (y 0-L) := by
      ext s
      have h := oyGiventalFiniteInsertion_apply_tail 0 x y d 0 s
      change W 1 s = oyGiventalFiniteInsertion 0 (Fin.tail x) (Fin.tail y) (y 0-L) 0 s at h
      rw [h,oyGiventalFiniteInsertion_apply_zero]
      rfl
    have h := oyGiventalFiniteInsertion_lastLinkAction (x 1) D (y 0) T.coe_nonneg
    change exp (x 1-y 0 0) = exp (finiteInsertionDriver (x 1) (y 0-L) T-y 0 T) +
      oyGiventalPairAction T (D+L) (finiteInsertionDriver (x 1) (y 0-L)) at h
    change exp (x 1-y 0 0) = exp (W 1 T-y 0 T)+oyGiventalPairAction T (W 0) (W 1)
    rw [h₀,h₁]
    exact h
  | succ n ih =>
    intro W
    let D := finiteInsertionDriver (x 0) d
    let L := finiteInsertionCorrection D (y 0)
    let d' := y 0-L
    let W' := oyGiventalFiniteInsertion (n+1) (Fin.tail x) (Fin.tail y) d'
    have h₀ : W 0 = D+L := by
      ext s
      exact oyGiventalFiniteInsertion_apply_head (n+1) x y d s
    have hTail (i : Fin (n+2)) : W i.succ = W' i := by
      ext s
      exact oyGiventalFiniteInsertion_apply_tail (n+1) x y d i s
    let D' := finiteInsertionDriver (x 1) (y 0-L)
    have h₁ : W' 0 = D'+finiteInsertionCorrection D' (y 1) := by
      ext s
      exact oyGiventalFiniteInsertion_apply_head n (Fin.tail x) (Fin.tail y) d' s
    have hHead : exp (x 1-y 0 0)+oyGiventalPairAction T (y 0) (y 1) =
        exp (W' 0 T-y 0 T)+oyGiventalPairAction T (W 0) (W' 0) := by
      rw [h₀,h₁]
      exact oyGiventalFiniteInsertion_adjacentLinkAction (x 1) D (y 0) (y 1) T
    have hRest := ih (Fin.tail x) (Fin.tail y) d'
    change (∑ i : Fin (n+1), exp (x i.succ.succ-y i.succ 0)) +
        (∑ i : Fin n, oyGiventalPairAction T (y i.castSucc.succ) (y i.succ.succ)) =
      ∑ i : Fin (n+1), (exp (W' i.succ T-y i.succ T)+
        oyGiventalPairAction T (W' i.castSucc) (W' i.succ)) at hRest
    have hL := Fin.sum_univ_succ (fun i : Fin (n+2) ↦ exp (x i.succ-y i 0))
    have hA := Fin.sum_univ_succ (fun i : Fin (n+1) ↦ oyGiventalPairAction T (y i.castSucc) (y i.succ))
    have hR := Fin.sum_univ_succ (fun i : Fin (n+2) ↦ exp (W i.succ T-y i T)+
      oyGiventalPairAction T (W i.castSucc) (W i.succ))
    rw [hL,hA,hR]
    simp only [Fin.castSucc_zero,hTail,Fin.castSucc_succ]
    change (exp (x 1-y 0 0)+(∑ i : Fin (n+1), exp (x i.succ.succ-y i.succ 0))) +
      (oyGiventalPairAction T (y 0) (y 1)+
        (∑ i : Fin n, oyGiventalPairAction T (y i.castSucc.succ) (y i.succ.succ))) =
      (exp (W' 0 T-y 0 T)+oyGiventalPairAction T (W 0) (W' 0)) +
        ∑ i : Fin (n+1), (exp (W' i.succ T-y i.succ T)+
          oyGiventalPairAction T (W' i.castSucc) (W' i.succ))
    linarith

end HalfSpaceKPZ.Polymer
