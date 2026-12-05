module

public import HalfSpaceKPZ.Polymer.TowerRectangleCoordinates
public import HalfSpaceKPZ.Polymer.TowerStripRecovery

/-! # Reading both crossing transfers of a rectangular gRSK output -/

public section

open Finset MeasureTheory

namespace HalfSpaceKPZ.Polymer

private noncomputable def rectangleFlagPrefix {m n : ℕ} (x : TowerRectangleIndex m n → ℝ)
    (k j : Fin (n+2)) : ℝ :=
  if hk : k.val = 0 then 1
  else if h : k.val ≤ m+1 ∧ k.val ≤ j.val then
    ∏ r ∈ range k.val, Real.exp (x (grskDiagonalCell (Fin.last m) ⟨j.val-1,by omega⟩ r))
  else 0

private theorem rectangleFlagPrefix_measurable (m n : ℕ) :
    Measurable (rectangleFlagPrefix (m := m) (n := n)) := by
  refine Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ ?_
  unfold rectangleFlagPrefix
  split_ifs
  · exact measurable_const
  · exact Finset.measurable_prod _ fun _ _ ↦ Real.measurable_exp.comp (measurable_pi_apply _)
  · exact measurable_const

private theorem rectangleFlagPrefix_congr {m n : ℕ} {x y : TowerRectangleIndex m n → ℝ}
    (h : ∀ p : TowerRectangleIndex m n, m+p.2.val ≤ n+p.1.val → x p = y p) :
    rectangleFlagPrefix x = rectangleFlagPrefix y := by
  funext k j
  unfold rectangleFlagPrefix
  split_ifs with hk hj
  · rfl
  · apply prod_congr rfl
    intro r hr
    have hkr := mem_range.mp hr
    have hm := hj.1
    have hn := hj.2
    rw [h _ (by simp only [grskDiagonalCell,Fin.val_last]; omega)]
  · rfl

private theorem rectangleFlagPrefix_eq {m n : ℕ} (w : GRSKRectangle (m+1) (n+1)) :
    rectangleFlagPrefix (logArray (geometricRSKRectangle _ _ w)) =
      fun k j : Fin (n+2) ↦ if k.val ≤ m+1 then stripFlagMinor (grskRows w le_rfl) k.val j.val else 0 := by
  funext k j
  by_cases hk : k.val = 0
  · rw [rectangleFlagPrefix,dite_eq_left hk,hk,ite_eq_left (Nat.zero_le _),stripFlagMinor_zero _ (by omega)]
  · by_cases h : k.val ≤ m+1 ∧ k.val ≤ j.val
    · rw [rectangleFlagPrefix,dite_eq_right hk,dite_eq_left h,ite_eq_left h.1]
      let c : Fin (n+1) := ⟨j.val-1,by omega⟩
      have hc : c.val+1 = j.val := by dsimp [c]; omega
      have hvalid : k.val ≤ min (Fin.last m).val c.val + 1 := by
        simp only [Fin.val_last]
        omega
      change (∏ r ∈ range k.val, Real.exp (logArray (geometricRSKRectangle _ _ w)
        (grskDiagonalCell (Fin.last m) c r))) = _
      simp only [logArray,Real.exp_log (Subtype.property _)]
      change grskDiagonalProduct (geometricRSKRectangle _ _ w) (Fin.last m) c k.val = _
      rw [grskDiagonalProduct_eq_prefix_edge w (Fin.last m,c) (Or.inl rfl) hvalid,
        grskPrefixProduct_eq_grskFlag _ _ _ hvalid,grskFlag]
      change stripFlagMinor (grskRows w le_rfl) k.val (c.val+1) = _
      rw [hc]
    · rw [rectangleFlagPrefix,dite_eq_right hk,dite_eq_right h]
      by_cases h' : k.val ≤ m+1
      · rw [ite_eq_left h',stripFlagMinor,dite_eq_right (fun hj ↦ h ⟨h',hj.1⟩)]
      · rw [ite_eq_right h']

/-- The diagonal and the strict lower pattern determine the full transfer
from the bottom edge to the top edge of the input rectangle. -/
theorem exists_measurable_towerRectangleVerticalTransfer (m n : ℕ) :
    ∃ V : ((TowerRectangleDiagonal m n → ℝ) × (TowerRectangleLower m n → ℝ)) →
      (Fin (n+1) → Fin (n+1) → ℝ), Measurable V ∧
      ∀ w : GRSKRectangle (m+1) (n+1),
        let z := towerRectangleCoordinates m n (logArray (geometricRSKRectangle _ _ w))
        V (z.1,z.2.1) = stripTransfer (grskRows w le_rfl) := by
  obtain ⟨recover,mR,hR⟩ := exists_measurable_stripTransfer_of_flagPrefix (n+1) (m+1)
  let pad (z : (TowerRectangleDiagonal m n → ℝ) × (TowerRectangleLower m n → ℝ)) :=
    (towerRectangleCoordinates m n).symm (z.1,z.2,0)
  have mP : Measurable pad := (towerRectangleCoordinates m n).symm.measurable.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  refine ⟨recover ∘ rectangleFlagPrefix ∘ pad,mR.comp ((rectangleFlagPrefix_measurable m n).comp mP),?_⟩
  intro w z
  let x := logArray (geometricRSKRectangle (m+1) (n+1) w)
  let y := pad (z.1,z.2.1)
  have hy : towerRectangleCoordinates m n y = (z.1,z.2.1,0) :=
    (towerRectangleCoordinates m n).apply_symm_apply _
  have hY (p : TowerRectangleIndex m n) (hp : m+p.2.val ≤ n+p.1.val) : y p = x p := by
    rcases hp.lt_or_eq with h | h
    · let q : TowerRectangleLower m n := ⟨p,h⟩
      rw [← towerRectangleCoordinates_lower y q,← towerRectangleCoordinates_lower x q,hy]
    · let q : TowerRectangleDiagonal m n := ⟨p,h.symm⟩
      rw [← towerRectangleCoordinates_diagonal y q,← towerRectangleCoordinates_diagonal x q,hy]
  change recover (rectangleFlagPrefix y) = _
  rw [rectangleFlagPrefix_congr hY]
  dsimp only [x]
  rw [rectangleFlagPrefix_eq]
  exact hR (grskRows w le_rfl) (length_grskRows w le_rfl) (grskRows_pos w le_rfl)

/-- The diagonal and the strict upper pattern determine the full transfer
from the left edge to the right edge of the input rectangle. -/
theorem exists_measurable_towerRectangleHorizontalTransfer (m n : ℕ) :
    ∃ H : ((TowerRectangleDiagonal m n → ℝ) × (TowerRectangleUpper m n → ℝ)) →
      (Fin (m+1) → Fin (m+1) → ℝ), Measurable H ∧
      ∀ w : GRSKRectangle (m+1) (n+1),
        let z := towerRectangleCoordinates m n (logArray (geometricRSKRectangle _ _ w))
        H (z.1,z.2.2) = stripTransfer (grskRows (grskTranspose w) le_rfl) := by
  obtain ⟨V,mV,hV⟩ := exists_measurable_towerRectangleVerticalTransfer n m
  let d (p : TowerRectangleDiagonal n m) : TowerRectangleDiagonal m n := ⟨p.val.swap,p.property.symm⟩
  let s (p : TowerRectangleLower n m) : TowerRectangleUpper m n := ⟨p.val.swap,p.property⟩
  let swap (z : (TowerRectangleDiagonal m n → ℝ) × (TowerRectangleUpper m n → ℝ)) :=
    (z.1 ∘ d,z.2 ∘ s)
  have mswap : Measurable swap := (Measurable.of_eval fun p ↦ (measurable_pi_apply (d p)).comp measurable_fst).prodMk
    (Measurable.of_eval fun p ↦ (measurable_pi_apply (s p)).comp measurable_snd)
  refine ⟨V ∘ swap,mV.comp mswap,?_⟩
  intro w z
  have h := hV (grskTranspose w)
  rw [← geometricRSKRectangle_transpose] at h
  let x := logArray (geometricRSKRectangle (m+1) (n+1) w)
  let y := logArray (grskTranspose (geometricRSKRectangle (m+1) (n+1) w))
  have he : swap (z.1,z.2.2) = ((towerRectangleCoordinates n m y).1,(towerRectangleCoordinates n m y).2.1) := by
    apply Prod.ext
    · funext p
      change z.1 (d p) = (towerRectangleCoordinates n m y).1 p
      change (towerRectangleCoordinates m n x).1 (d p) = (towerRectangleCoordinates n m y).1 p
      rw [towerRectangleCoordinates_diagonal x (d p),towerRectangleCoordinates_diagonal y p]
      rfl
    · funext p
      change z.2.2 (s p) = (towerRectangleCoordinates n m y).2.1 p
      change (towerRectangleCoordinates m n x).2.2 (s p) = (towerRectangleCoordinates n m y).2.1 p
      rw [towerRectangleCoordinates_upper x (s p),towerRectangleCoordinates_lower y p]
      rfl
  exact (congrArg V he).trans h

end HalfSpaceKPZ.Polymer
