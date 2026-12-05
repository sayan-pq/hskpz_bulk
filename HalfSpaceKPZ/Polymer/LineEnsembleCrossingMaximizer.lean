module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageLineCut
import Mathlib.Algebra.BigOperators.Fin

/-! # Realizing a maximizing line cut as a full maximizing path -/

noncomputable section

public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- A maximizing cut time is the crossing time of a maximizing path.
The path concatenates the two ordered maximizing clocks at the cut. -/
theorem exists_lineEnsembleLastPassage_maximizer_of_lineCut (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s u t : ℝ} (hu : u ∈ Icc s t)
    (hCut : lineEnsembleLastPassage f base (k+1+l) s t =
      lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u t) :
    ∃ p ∈ lineEnsembleJumpTimes (k+1+l) s t,
      p ⟨l+1,by omega⟩ = u ∧
      lineEnsembleLastPassage f base (k+1+l) s t = lineEnsemblePathWeight f base (k+1+l) p := by
  obtain ⟨v,hv,hvMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f (base+k+1) l hu.1
  obtain ⟨w,hw,hwMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hu.2
  let p (i : Fin (k+1+l+2)) : ℝ :=
    if h : i.val < l+1 then v ⟨i.val,by omega⟩ else w ⟨i.val-(l+1),by omega⟩
  have hLeft (i : Fin (k+1+l+2)) (hi : i.val ≤ l+1) : p i = v ⟨i.val,by omega⟩ := by
    by_cases h : i.val < l+1
    · exact dite_eq_left h
    · have his : i.val = l+1 := by omega
      have h₁ : (⟨i.val-(l+1),by omega⟩ : Fin (k+2)) = 0 := Fin.ext (by simp [his])
      have h₂ : (⟨i.val,by omega⟩ : Fin (l+2)) = Fin.last (l+1) := Fin.ext (by simp [his])
      unfold p
      rw [dite_eq_right h,h₁,h₂,hw.2.1,hv.2.2]
  have hRight (i : Fin (k+1+l+2)) (hi : l+1 ≤ i.val) : p i = w ⟨i.val-(l+1),by omega⟩ :=
    dite_eq_right (not_lt_of_ge hi)
  have hm : Monotone p := by
    intro i j hij
    change i.val ≤ j.val at hij
    by_cases hj : j.val ≤ l+1
    · rw [hLeft i (hij.trans hj),hLeft j hj]
      exact hv.1 hij
    · by_cases hi : l+1 ≤ i.val
      · rw [hRight i hi,hRight j (by omega)]
        exact hw.1 (show i.val-(l+1) ≤ j.val-(l+1) by omega)
      · rw [hLeft i (by omega), hRight j (by omega)]
        calc
          _ ≤ v (Fin.last (l+1)) := hv.1 (Fin.le_last _)
          _ = w 0 := hv.2.2.trans hw.2.1.symm
          _ ≤ _ := hw.1 (Fin.zero_le _)
  have hp0 : p 0 = s := by rw [hLeft _ (by simp)]; exact hv.2.1
  have hpt : p (Fin.last (k+1+l+1)) = t := by
    rw [hRight _ (by simp)]
    have ht : (⟨(Fin.last (k+1+l+1)).val-(l+1),by simp⟩ : Fin (k+2)) = Fin.last (k+1) :=
      Fin.ext (by simp)
    rw [ht,hw.2.2]
  have hpu : p ⟨l+1,by omega⟩ = u := by
    rw [hRight _ le_rfl]
    have he : (⟨(l+1)-(l+1),by omega⟩ : Fin (k+2)) = 0 := Fin.ext (by simp)
    exact (congrArg w he).trans hw.2.1
  refine ⟨p,⟨hm,hp0,hpt⟩,hpu,?_⟩
  rw [hCut,hvMax,hwMax]
  unfold lineEnsemblePathWeight
  let e : Fin (l+1) ⊕ Fin (k+1) ≃ Fin (k+1+l+1) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have he : (e (.inl j)).val = j.val := by rfl
    rw [hLeft _ (by simp only [Fin.val_succ,he]; omega),hLeft _ (by
      simp only [Fin.val_castSucc,he]; omega)]
    have hIndex : base+(k+1+l-(e (.inl j)).val) = base+k+1+(l-j.val) := by rw [he]; omega
    rw [hIndex]
    rfl
  · apply Finset.sum_congr rfl
    intro j _
    have he : (e (.inr j)).val = (l+1)+j.val := by rfl
    rw [hRight _ (by simp only [Fin.val_succ,he]; omega),hRight _ (by
      simp only [Fin.val_castSucc,he]; omega)]
    have hIndex : base+(k+1+l-(e (.inr j)).val) = base+(k-j.val) := by rw [he]; omega
    rw [hIndex]
    have h₁ : (⟨(e (.inr j)).succ.val-(l+1),by simp only [Fin.val_succ,he]; omega⟩ : Fin (k+2)) = j.succ :=
      Fin.ext (by simp only [Fin.val_succ,he]; omega)
    have h₂ : (⟨(e (.inr j)).castSucc.val-(l+1),by simp only [Fin.val_castSucc,he]; omega⟩ : Fin (k+2)) = j.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc,he]; omega)
    rw [h₁,h₂]

end HalfSpaceKPZ.Polymer
