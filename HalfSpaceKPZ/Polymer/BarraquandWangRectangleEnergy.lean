module

public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleDiagonal
public import HalfSpaceKPZ.Polymer.WhittakerBaxterIntertwining

/-! # The rectangular energy in strip and triangular coordinates -/

noncomputable section

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

private def bwIncomingNorth {r c : ℕ} (T : GRSKRectangle r c) (p : Fin r × Fin c) : ℝ :=
  if p.1.val = 0 then 0 else (T (previousIndex p.1,p.2)).val / (T p).val

private def bwIncomingWest {r c : ℕ} (T : GRSKRectangle r c) (p : Fin r × Fin c) : ℝ :=
  if p.2.val = 0 then 0 else (T (p.1,previousIndex p.2)).val / (T p).val

private theorem bwReciprocalEnergy_edges {r c : ℕ} (T : GRSKRectangle (r+1) (c+1)) :
    grskReciprocalEnergy T = 1/(T (0,0)).val + ∑ p, (bwIncomingNorth T p+bwIncomingWest T p) := by
  classical
  have he (p : Fin (r+1) × Fin (c+1)) :
      grskIncoming T p.1 p.2 / (T p).val =
        (if p = (0,0) then 1/(T (0,0)).val else 0) + (bwIncomingNorth T p+bwIncomingWest T p) := by
    have h (u : Fin (r+1)) (v : Fin (c+1)) : (u,v) = (0,0) ↔ u.val = 0 ∧ v.val = 0 := by
      rw [Prod.mk.injEq,Fin.ext_iff,Fin.ext_iff,Fin.val_zero,Fin.val_zero]
    rcases p with ⟨i,j⟩
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · obtain rfl : i = 0 := Fin.ext hi
      obtain rfl : j = 0 := Fin.ext hj
      simp [grskIncoming,bwIncomingNorth,bwIncomingWest]
    · simp [grskIncoming,bwIncomingNorth,bwIncomingWest,h,hi,hj]
    · simp [grskIncoming,bwIncomingNorth,bwIncomingWest,h,hi,hj]
    · simp [grskIncoming,bwIncomingNorth,bwIncomingWest,h,hi,hj,add_div]
  unfold grskReciprocalEnergy grskEnergyOn
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]

private theorem bwLowerEnergy_split {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) :
    grskLowerEnergy T =
      (∑ p : GRSKStrictLowerIndex (n+1), (bwIncomingNorth T p.val + bwIncomingWest T p.val)) +
        ∑ i, bwIncomingWest T (i,i) := by
  classical
  have h (p : Fin (n+1) × Fin (n+1)) :
      grskLowerIncoming T p.1 p.2 / (T p).val =
        (if p.2 < p.1 then bwIncomingNorth T p + bwIncomingWest T p else 0) +
          (if p.2 = p.1 then bwIncomingWest T (p.1,p.1) else 0) := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy j i with hi | rfl | hi
    · have hz : i.val ≠ 0 := by omega
      by_cases hj : j.val = 0 <;>
        simp [grskLowerIncoming,bwIncomingNorth,bwIncomingWest,hi,hi.le,hi.ne,hz,hj,add_div]
    · by_cases h0 : j.val = 0 <;> simp [grskLowerIncoming,bwIncomingWest,h0]
    · simp [grskLowerIncoming,hi.not_gt,hi.not_ge,hi.ne']
  unfold grskLowerEnergy
  simp_rw [h]
  rw [sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun p : Fin (n+1) × Fin (n+1) ↦ p.2 < p.1)
      (univ.filter (fun p ↦ p.2 < p.1)) (fun p ↦ by simp only [mem_filter,mem_univ,true_and])
      (fun p ↦ bwIncomingNorth T p + bwIncomingWest T p)
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq',mem_univ,ite_true]

private theorem bwRectangle_leftOff_edges {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (p : GRSKStrictLowerIndex (n+1)) :
    bwIncomingNorth T ((bwRectangleCellEquiv n h).symm (Sum.inl p)) +
      bwIncomingWest T ((bwRectangleCellEquiv n h).symm (Sum.inl p)) =
      bwIncomingNorth (bwRectangleLeftPattern T) p.val + bwIncomingWest (bwRectangleLeftPattern T) p.val := by
  rw [bwRectangleCellEquiv_symm_left]
  have hh (i : Fin (n+1)) :
      previousIndex (Fin.castLE (by omega : n+1 ≤ h+n+1) i) =
        Fin.castLE (by omega : n+1 ≤ h+n+1) (previousIndex i) := Fin.ext rfl
  simp only [bwIncomingNorth,bwIncomingWest,bwRectangleLeftPattern,Fin.val_castLE,hh]
  exact add_comm _ _

private theorem bwRectangle_rightOff_edges {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (p : GRSKStrictLowerIndex (n+1)) :
    bwIncomingNorth T ((bwRectangleCellEquiv n h).symm (Sum.inr (Sum.inr p))) +
      bwIncomingWest T ((bwRectangleCellEquiv n h).symm (Sum.inr (Sum.inr p))) =
      bwIncomingNorth (bwRectangleRightPattern T) p.val + bwIncomingWest (bwRectangleRightPattern T) p.val := by
  rw [bwRectangleCellEquiv_symm_right]
  have hi := p.property
  change p.val.2.val < p.val.1.val at hi
  have h0 : p.val.1.val ≠ 0 := by omega
  have hp : previousIndex (⟨h+p.val.1.val,by have := p.val.1.isLt; omega⟩ : Fin (h+n+1)) =
      ⟨h+(previousIndex p.val.1).val,by have := (previousIndex p.val.1).isLt; omega⟩ := by
    apply Fin.ext
    change h+p.val.1.val-1 = h+(p.val.1.val-1)
    omega
  simp [bwIncomingNorth,bwIncomingWest,bwRectangleRightPattern,h0,hp]

/-- The edge energy between adjacent full-width rectangle diagonals. -/
@[expose] def bwRectangleStripEnergy {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (e : Fin h) : ℝ :=
  (∑ j : Fin (n+1), (T (bwRectangleStripCell e.castSucc j)).val /
    (T (bwRectangleStripCell e.succ j)).val) +
  ∑ j : Fin n, (T (bwRectangleStripCell e.succ j.castSucc)).val /
    (T (bwRectangleStripCell e.castSucc j.succ)).val

private theorem bwRectangle_stripNorth_zero {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (j : Fin (n+1)) :
    bwIncomingNorth T (bwRectangleStripCell (0 : Fin (h+1)) j) =
      bwIncomingWest (bwRectangleLeftPattern T) (j,j) := by
  have hp : (bwRectangleStripCell (0 : Fin (h+1)) j).1 =
      Fin.castLE (by omega : n+1 ≤ h+n+1) j := Fin.ext (zero_add _)
  have hh :
      previousIndex (Fin.castLE (by omega : n+1 ≤ h+n+1) j) =
        Fin.castLE (by omega : n+1 ≤ h+n+1) (previousIndex j) := Fin.ext rfl
  rw [show bwRectangleStripCell (0 : Fin (h+1)) j = (Fin.castLE (by omega) j,j) from Prod.ext hp rfl]
  simp only [bwIncomingNorth,bwIncomingWest,bwRectangleLeftPattern,Fin.val_castLE,hh]

private theorem bwRectangle_stripNorth_succ {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (e : Fin h) (j : Fin (n+1)) :
    bwIncomingNorth T (bwRectangleStripCell e.succ j) =
      (T (bwRectangleStripCell e.castSucc j)).val / (T (bwRectangleStripCell e.succ j)).val := by
  have h0 : (bwRectangleStripCell e.succ j).1.val ≠ 0 := by simp [bwRectangleStripCell]
  have hp : (previousIndex (bwRectangleStripCell e.succ j).1,j) =
      bwRectangleStripCell e.castSucc j := by
    refine Prod.ext (Fin.ext ?_) rfl
    simp [bwRectangleStripCell,previousIndex]
  unfold bwIncomingNorth
  rw [ite_eq_right h0]
  change (T (previousIndex (bwRectangleStripCell e.succ j).1,j)).val /
      (T (bwRectangleStripCell e.succ j)).val = _
  rw [hp]

private theorem bwRectangle_stripWest_last {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (j : Fin (n+1)) :
    bwIncomingWest T (bwRectangleStripCell (Fin.last h) j) =
      bwIncomingWest (bwRectangleRightPattern T) (j,j) := rfl

private theorem bwRectangle_stripWest_castSucc {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (e : Fin h) :
    (∑ j : Fin (n+1), bwIncomingWest T (bwRectangleStripCell e.castSucc j)) =
      ∑ j : Fin n, (T (bwRectangleStripCell e.succ j.castSucc)).val /
      (T (bwRectangleStripCell e.castSucc j.succ)).val := by
  rw [Fin.sum_univ_succ]
  simp only [bwIncomingWest,bwRectangleStripCell,Fin.val_zero,ite_true,zero_add,Fin.val_succ,
    Nat.succ_ne_zero,ite_false,Fin.val_castSucc]
  apply sum_congr rfl
  intro j _
  have hp : previousIndex j.succ = j.castSucc := Fin.ext rfl
  have hj : (⟨e.val+(j.val+1),by have := e.isLt; have := j.isLt; omega⟩ : Fin (h+n+1)) =
      ⟨(e.val+1)+j.val,by have := e.isLt; have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
  rw [hp,hj]

/-- The exact rectangular energy is the sum of the northwest term, the
two triangular energies and the full-width strip links. -/
theorem grskReciprocalEnergy_bwRectangle_split {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1)) :
    grskReciprocalEnergy T =
      1/(T (0,0)).val + grskLowerEnergy (bwRectangleLeftPattern T) +
        (∑ e : Fin h, bwRectangleStripEnergy T e) + grskLowerEnergy (bwRectangleRightPattern T) := by
  let f (p : Fin (h+n+1) × Fin (n+1)) := bwIncomingNorth T p+bwIncomingWest T p
  have hR := (Equiv.sum_comp (bwRectangleCellEquiv n h).symm f).symm
  rw [bwReciprocalEnergy_edges]
  change 1/(T (0,0)).val + (∑ p, f p) = _
  rw [hR,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    bwLowerEnergy_split,bwLowerEnergy_split]
  simp_rw [f,bwRectangle_leftOff_edges,bwRectangle_rightOff_edges,bwRectangleCellEquiv_symm_strip]
  have hS : (∑ e : Fin (h+1), ∑ j : Fin (n+1),
      (bwIncomingNorth T (bwRectangleStripCell e j)+bwIncomingWest T (bwRectangleStripCell e j))) =
      (∑ j, bwIncomingWest (bwRectangleLeftPattern T) (j,j)) +
        (∑ e : Fin h, bwRectangleStripEnergy T e) +
        ∑ j, bwIncomingWest (bwRectangleRightPattern T) (j,j) := by
    simp_rw [sum_add_distrib]
    rw [Fin.sum_univ_succ (fun e : Fin (h+1) ↦ ∑ j : Fin (n+1), bwIncomingNorth T (bwRectangleStripCell e j)),
      Fin.sum_univ_castSucc (fun e : Fin (h+1) ↦ ∑ j : Fin (n+1), bwIncomingWest T (bwRectangleStripCell e j))]
    simp_rw [bwRectangle_stripNorth_zero,bwRectangle_stripNorth_succ,
      bwRectangle_stripWest_castSucc,bwRectangle_stripWest_last,bwRectangleStripEnergy]
    rw [Finset.sum_add_distrib]
    ring
  rw [hS]
  ring

end HalfSpaceKPZ.Polymer
