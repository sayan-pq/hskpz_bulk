module

public import HalfSpaceKPZ.Polymer.FiniteRankWindowInteriorGrids
public import HalfSpaceKPZ.Probability.ConsecutiveGridSplit
import HalfSpaceKPZ.Polymer.QuenchedBridgeOneCut
import Mathlib.Data.Finset.Sort

/-! # Sorting exterior and interior queries into a single augmented grid -/

noncomputable section
public section

open Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The exterior query blocks include both retained endpoints. The
middle queries are relative to the left endpoint in the physical clock. -/
structure FiniteRankWindowOrderedQueries {a : ℝ} {T : ℝ≥0}
    (S : Finset (FiniteRankOutsideTime a T)) (U : Finset (Iic T : Set ℝ≥0)) where
  leftSteps : ℕ
  rightSteps : ℕ
  left : Fin (leftSteps+1) → ℝ
  right : Fin (rightSteps+1) → ℝ
  middle : Fin U.card → ℝ≥0
  left_strictMono : StrictMono left
  right_strictMono : StrictMono right
  middle_strictMono : StrictMono middle
  left_last : left (Fin.last leftSteps) = a
  right_zero : right 0 = a+(T:ℝ)
  middle_between : ∀ i, middle i ∈ Ioo 0 T
  outsideIndex : S → Fin ((leftSteps+1)+(rightSteps+1))
  interiorIndex : U → Fin U.card
  outside_lookup : ∀ i : S, Fin.append (m := leftSteps+1) (n := rightSteps+1) left right
    (outsideIndex i) = i.val.val
  interior_lookup : ∀ i : U, middle (interiorIndex i) = i.val.val
  outside_represented : ∀ j, ∃ i : S,
    Fin.append (m := leftSteps+1) (n := rightSteps+1) left right j = i.val.val

/-- Sort each group, using the maximal left query and minimal right
query as the two retained endpoints. -/
@[expose] def finiteRankWindowOrderedQueries {a : ℝ} {T : ℝ≥0}
    (S : Finset (FiniteRankOutsideTime a T)) (U : Finset (Iic T : Set ℝ≥0))
    (hL : finiteRankOutsideLeft a T ∈ S) (hR : finiteRankOutsideRight a T ∈ S)
    (hU : ∀ i ∈ U, i.val ∈ Ioo 0 T) :
    FiniteRankWindowOrderedQueries S U := by
  let L := S.filter (fun q ↦ q.val ≤ a)
  let R := S.filter (fun q ↦ a+(T:ℝ) ≤ q.val)
  have hLeft : finiteRankOutsideLeft a T ∈ L := Finset.mem_filter.mpr ⟨hL,le_rfl⟩
  have hRight : finiteRankOutsideRight a T ∈ R := Finset.mem_filter.mpr ⟨hR,le_rfl⟩
  let l := L.card-1
  let r := R.card-1
  let eL : Fin (l+1) ≃o L := L.orderIsoOfFin (by
    have h := Finset.card_pos.mpr ⟨_,hLeft⟩
    dsimp [l]
    omega)
  let eR : Fin (r+1) ≃o R := R.orderIsoOfFin (by
    have h := Finset.card_pos.mpr ⟨_,hRight⟩
    dsimp [r]
    omega)
  let eM : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let s (i : Fin (l+1)) := (eL i).val.val
  let t (i : Fin (r+1)) := (eR i).val.val
  let τ (i : Fin U.card) := (eM i).val.val
  have hs : StrictMono s := eL.strictMono
  have ht : StrictMono t := eR.strictMono
  have hτ : StrictMono τ := eM.strictMono
  let iL := eL.symm ⟨finiteRankOutsideLeft a T,hLeft⟩
  let iR := eR.symm ⟨finiteRankOutsideRight a T,hRight⟩
  have h₁ : s iL = a := by
    unfold s iL
    rw [eL.apply_symm_apply]
    rfl
  have h₂ : t iR = a+(T:ℝ) := by
    unfold t iR
    rw [eR.apply_symm_apply]
    rfl
  have hSL : s (Fin.last l) = a := by
    apply le_antisymm (Finset.mem_filter.mp (eL (Fin.last l)).property).2
    exact h₁.symm.trans_le (hs.monotone (Fin.le_last iL))
  have hTR : t 0 = a+(T:ℝ) := by
    apply le_antisymm ?_ (Finset.mem_filter.mp (eR 0).property).2
    exact (ht.monotone (show 0 ≤ iR from zero_le)).trans_eq h₂
  let readIndex (q : S) : Fin ((l+1)+(r+1)) :=
    if h : q.val.val ≤ a then
      Fin.castAdd (r+1) (eL.symm ⟨q.val,Finset.mem_filter.mpr ⟨q.property,h⟩⟩)
    else Fin.natAdd (l+1)
      (eR.symm ⟨q.val,Finset.mem_filter.mpr ⟨q.property,q.val.property.resolve_left h⟩⟩)
  refine ⟨l,r,s,t,τ,hs,ht,hτ,hSL,hTR,fun i ↦ hU _ (eM i).property,readIndex,eM.symm,?_,?_,?_⟩
  · intro q
    by_cases h : q.val.val ≤ a
    · simp only [readIndex,dite_eq_left h,Fin.append_left]
      change (eL (eL.symm ⟨q.val,_⟩)).val.val = q.val.val
      rw [eL.apply_symm_apply]
    · simp only [readIndex,dite_eq_right h,Fin.append_right]
      change (eR (eR.symm ⟨q.val,_⟩)).val.val = q.val.val
      rw [eR.apply_symm_apply]
  · intro q
    unfold τ
    rw [eM.apply_symm_apply]
  · intro i
    refine Fin.addCases (m := l+1) (n := r+1) (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact ⟨⟨(eL j).val,(Finset.mem_filter.mp (eL j).property).1⟩,Fin.append_left s t j⟩
    · exact ⟨⟨(eR j).val,(Finset.mem_filter.mp (eR j).property).1⟩,Fin.append_right s t j⟩

namespace FiniteRankWindowOrderedQueries

variable {a : ℝ} {T : ℝ≥0}
  {S : Finset (FiniteRankOutsideTime a T)} {U : Finset (Iic T : Set ℝ≥0)}
  (G : FiniteRankWindowOrderedQueries S U)

/-- Coarse query grid with both resampling endpoints retained. -/
@[expose] def outsideTimes : Fin ((G.leftSteps+1)+(G.rightSteps+1)) → ℝ :=
  Fin.append (m := G.leftSteps+1) (n := G.rightSteps+1) G.left G.right

/-- All queries in chronological order, using absolute physical time. -/
@[expose] def fullTimes : Fin ((G.leftSteps+1)+(U.card+(G.rightSteps+1))) → ℝ :=
  Fin.append (m := G.leftSteps+1) (n := U.card+(G.rightSteps+1)) G.left
    (Fin.append (fun j ↦ a+(G.middle j:ℝ)) G.right)

theorem left_le (i : Fin (G.leftSteps+1)) : G.left i ≤ a :=
  (G.left_strictMono.monotone (Fin.le_last i)).trans_eq G.left_last

theorem right_ge (i : Fin (G.rightSteps+1)) : a+(T:ℝ) ≤ G.right i :=
  G.right_zero.symm.trans_le (G.right_strictMono.monotone (show 0 ≤ i from zero_le))

theorem strictMono_outsideTimes (hT : 0 < T) : StrictMono G.outsideTimes := by
  apply strictMono_append_of_lt _ _ G.left_strictMono G.right_strictMono
  intro i j
  exact (G.left_le i).trans_lt ((lt_add_of_pos_right _ (by exact_mod_cast hT)).trans_le (G.right_ge j))

theorem strictMono_fullTimes (hT : 0 < T) : StrictMono G.fullTimes := by
  have hMiddle : StrictMono (fun j ↦ a+(G.middle j:ℝ)) := fun i j h ↦ by
    have h' : (G.middle i:ℝ) < (G.middle j:ℝ) := by exact_mod_cast G.middle_strictMono h
    exact add_lt_add_right h' a
  have hMR : ∀ i j, a+(G.middle i:ℝ) < G.right j := by
    intro i j
    have hi : (G.middle i:ℝ) < (T:ℝ) := by exact_mod_cast (G.middle_between i).2
    exact (add_lt_add_right hi a).trans_le (G.right_ge j)
  refine strictMono_append_of_lt _ _ G.left_strictMono
    (strictMono_append_of_lt _ _ hMiddle G.right_strictMono hMR) (fun i j ↦ ?_)
  refine Fin.addCases (m := U.card) (n := G.rightSteps+1) (fun k ↦ ?_) (fun k ↦ ?_) j
  · rw [Fin.append_left]
    have hk : 0 < (G.middle k:ℝ) := by exact_mod_cast (G.middle_between k).1
    exact (G.left_le i).trans_lt (lt_add_of_pos_right _ hk)
  · rw [Fin.append_right]
    exact (G.left_le i).trans_lt ((lt_add_of_pos_right _ (by exact_mod_cast hT)).trans_le (G.right_ge k))

theorem outsideTimes_lookup (q : S) : G.outsideTimes (G.outsideIndex q) = q.val.val :=
  G.outside_lookup q


/-- Exterior query times with the evidence needed to evaluate a full
exterior path on its disconnected time domain. -/
@[expose] def outsideTimesSubtype :
    Fin ((G.leftSteps+1)+(G.rightSteps+1)) → FiniteRankOutsideTime a T :=
  Fin.append (m := G.leftSteps+1) (n := G.rightSteps+1)
    (fun i ↦ ⟨G.left i,Or.inl (G.left_le i)⟩) (fun i ↦ ⟨G.right i,Or.inr (G.right_ge i)⟩)

/-- Strictly interior queries as points on the compact window. -/
@[expose] def middleSubtype (i : Fin U.card) : Iic T :=
  ⟨G.middle i,(G.middle_between i).2.le⟩

theorem outsideTimesSubtype_val (i : Fin ((G.leftSteps+1)+(G.rightSteps+1))) :
    (G.outsideTimesSubtype i).val = G.outsideTimes i := by
  refine Fin.addCases (m := G.leftSteps+1) (n := G.rightSteps+1) (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [outsideTimesSubtype,outsideTimes,Fin.append_left,Fin.append_left]
  · rw [outsideTimesSubtype,outsideTimes,Fin.append_right,Fin.append_right]

theorem outsideTimesSubtype_lookup (q : S) :
    G.outsideTimesSubtype (G.outsideIndex q) = q.val :=
  Subtype.ext ((G.outsideTimesSubtype_val _).trans (G.outsideTimes_lookup q))

theorem middleSubtype_lookup (q : U) : G.middleSubtype (G.interiorIndex q) = q.val :=
  Subtype.ext (G.interior_lookup q)

end FiniteRankWindowOrderedQueries

end HalfSpaceKPZ.Polymer
