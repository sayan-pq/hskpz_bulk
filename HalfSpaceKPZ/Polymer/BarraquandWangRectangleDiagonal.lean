module

public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleTransform
public import HalfSpaceKPZ.Polymer.WhittakerGiventalCoordinates

/-! # Exact diagonal coordinates and type character of the Barraquand–Wang rectangle -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- The rectangle's left triangular pattern, in the native lower-triangular orientation. -/
@[expose] def bwRectangleLeftPattern {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1)) :
    GRSKRectangle (n+1) (n+1) :=
  fun p ↦ T (Fin.castLE (by omega) p.2,p.1)

/-- The rectangle's right triangular pattern, starting at lower diagonal `h`. -/
@[expose] def bwRectangleRightPattern {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1)) :
    GRSKRectangle (n+1) (n+1) :=
  fun p ↦ T (⟨h+p.1.val,by omega⟩,p.2)

/-- Coordinate of a point on a full-width lower diagonal. -/
@[expose] def bwRectangleStripCell {n h : ℕ} (e : Fin (h+1)) (j : Fin (n+1)) :
    Fin (h+n+1) × Fin (n+1) :=
  (⟨e.val+j.val,by omega⟩,j)

/-- The full-width lower diagonal in native log coordinates. -/
@[expose] def bwRectangleStripLog {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1))
    (e : Fin (h+1)) (j : Fin (n+1)) : ℝ :=
  log (T (bwRectangleStripCell e j)).val

/-- The index partition into the two triangular interiors and the full-width strip. -/
@[expose] def bwRectangleCellEquiv (n h : ℕ) :
    (Fin (h+n+1) × Fin (n+1)) ≃
      GRSKStrictLowerIndex (n+1) ⊕ ((Fin (h+1) × Fin (n+1)) ⊕ GRSKStrictLowerIndex (n+1)) where
  toFun p := if hu : p.1.val < p.2.val then
      Sum.inl ⟨(p.2,⟨p.1.val,p.2.isLt.trans' hu⟩),hu⟩
    else if hl : h+p.2.val < p.1.val then
      Sum.inr (Sum.inr ⟨(⟨p.1.val-h,by have := p.1.isLt; omega⟩,p.2),
        by change p.2.val < p.1.val-h; omega⟩)
    else Sum.inr (Sum.inl (⟨p.1.val-p.2.val,by omega⟩,p.2))
  invFun s := match s with
    | Sum.inl q => (Fin.castLE (by omega) q.val.2,q.val.1)
    | Sum.inr (Sum.inl q) => bwRectangleStripCell q.1 q.2
    | Sum.inr (Sum.inr q) => (⟨h+q.val.1.val,by have := q.val.1.isLt; omega⟩,q.val.2)
  left_inv p := by
    rcases p with ⟨i,j⟩
    dsimp
    split_ifs with hu hl
    · exact Prod.ext (Fin.ext rfl) rfl
    · refine Prod.ext (Fin.ext ?_) rfl
      dsimp
      omega
    · refine Prod.ext (Fin.ext ?_) rfl
      dsimp [bwRectangleStripCell]
      omega
  right_inv s := by
    rcases s with l | (⟨e,j⟩ | r)
    · have hh := l.property
      change l.val.2.val < l.val.1.val at hh
      simp only [Fin.val_castLE, dite_eq_left hh]
    · have hh := e.isLt
      dsimp only [bwRectangleStripCell]
      have hu : ¬e.val+j.val < j.val := by omega
      have hl : ¬h+j.val < e.val+j.val := by omega
      simp only [dite_eq_right hu, dite_eq_right hl, Nat.add_sub_cancel_right]
    · have hh := r.property
      change r.val.2.val < r.val.1.val at hh
      have hu : ¬h+r.val.1.val < r.val.2.val := by omega
      have hl : h+r.val.2.val < h+r.val.1.val := by omega
      simp only [dite_eq_right hu,dite_eq_left hl,Nat.add_sub_cancel_left]

theorem bwRectangleCellEquiv_symm_left {n h : ℕ} (q : GRSKStrictLowerIndex (n+1)) :
    (bwRectangleCellEquiv n h).symm (Sum.inl q) = (Fin.castLE (by omega) q.val.2,q.val.1) :=
  rfl

theorem bwRectangleCellEquiv_symm_strip {n h : ℕ} (e : Fin (h+1)) (j : Fin (n+1)) :
    (bwRectangleCellEquiv n h).symm (Sum.inr (Sum.inl (e,j))) = bwRectangleStripCell e j :=
  rfl

theorem bwRectangleCellEquiv_symm_right {n h : ℕ} (q : GRSKStrictLowerIndex (n+1)) :
    (bwRectangleCellEquiv n h).symm (Sum.inr (Sum.inr q)) =
      (⟨h+q.val.1.val,by have := q.val.1.isLt; omega⟩,q.val.2) :=
  rfl

private theorem sum_log_prefix_quotient {n : ℕ} (q : Fin (n+1) → ℝ)
    (hq : ∀ i, 0 < q i) :
    (∑ i, log (q i / if i.val = 0 then 1 else q (previousIndex i))) =
      log (q (Fin.last n)) := by
  have hDiv (i : Fin (n+1)) : (if i.val = 0 then 1 else q (previousIndex i)) ≠ 0 := by
    split_ifs <;> [exact one_ne_zero; exact (hq _).ne']
  simp_rw [log_div (hq _).ne' (hDiv _)]
  rw [Finset.sum_sub_distrib,Fin.sum_univ_succ (fun i : Fin (n+1) ↦
    log (if i.val = 0 then 1 else q (previousIndex i))) ,
    Fin.sum_univ_castSucc (fun i : Fin (n+1) ↦ log (q i))]
  have hp (i : Fin n) : previousIndex i.succ = i.castSucc := Fin.ext (by simp [previousIndex])
  simp only [Fin.val_zero,ite_true,log_one,zero_add,Fin.val_succ,Nat.succ_ne_zero,ite_false,hp]
  ring

private theorem sum_bwRectangle_rowLogType {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1)) :
    (∑ i, log (grskRectangularRowType T i)) =
      log (grskDiagonalProduct T (Fin.last (h+n)) (Fin.last n) (n+1)) := by
  let q (i : Fin (h+n+1)) := grskDiagonalProduct T i (Fin.last n) (min i.val n+1)
  have hq (i : Fin (h+n+1)) : 0 < q i := prod_pos fun _ _ ↦ (T _).property
  have he := sum_log_prefix_quotient q hq
  simpa only [q,grskRectangularRowType,Fin.val_last,min_eq_right (by omega : n ≤ h+n)] using he

private theorem sum_bwRectangle_columnLogType {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1)) :
    (∑ j, log (grskRectangularColumnType T j)) =
      log (grskDiagonalProduct T (Fin.last (h+n)) (Fin.last n) (n+1)) := by
  let q (j : Fin (n+1)) := grskDiagonalProduct T (Fin.last (h+n)) j (min (h+n) j.val+1)
  have hq (j : Fin (n+1)) : 0 < q j := prod_pos fun _ _ ↦ (T _).property
  have he := sum_log_prefix_quotient q hq
  simpa only [q,grskRectangularColumnType,Fin.val_last,min_eq_right (by omega : n ≤ h+n)] using he

private theorem bwRectangle_terminalLogProduct {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1)) :
    log (grskDiagonalProduct T (Fin.last (h+n)) (Fin.last n) (n+1)) =
      ∑ j, bwRectangleStripLog T (Fin.last h) j := by
  unfold grskDiagonalProduct
  rw [log_prod (fun k _ ↦ (T _).property.ne'),← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1)))]
  apply sum_congr rfl
  intro j _
  unfold bwRectangleStripLog
  congr 2
  apply congrArg T
  apply Prod.ext <;> apply Fin.ext
  · change (h+n)-j.rev.val = h+j.val
    simp only [Fin.val_rev]
    omega
  · change n-j.rev.val = j.val
    simp only [Fin.val_rev]
    omega

private theorem bwRectangle_firstRowLogType {n h : ℕ} (T : GRSKRectangle (h+n+1) (n+1)) :
    log (grskRectangularRowType T 0) = log (T (0,Fin.last n)).val := by
  simp only [grskRectangularRowType,Fin.val_zero,zero_min,zero_add,ite_true,div_one,
    grskDiagonalProduct,range_one,prod_singleton,grskDiagonalCell,Nat.sub_zero]
  rfl

/-- The rectangular type character telescopes to the terminal strip
diagonal and the exceptional first-row coordinate. -/
theorem grskRectangularSpectralLogWeight_bw {n h : ℕ}
    (T : GRSKRectangle (h+n+1) (n+1)) (θ α : ℝ) :
    grskRectangularSpectralLogWeight (wallTailRectangleRowParameter (h+n) θ (θ+α))
      (fun _ ↦ θ) T =
      -grskReciprocalEnergy T -
        (2*θ * (∑ j, bwRectangleStripLog T (Fin.last h) j)) - (α-θ)*log (T (0,Fin.last n)).val := by
  have hQ (i : Fin (h+n+1)) :
      wallTailRectangleRowParameter (h+n) θ (θ+α) i * log (grskRectangularRowType T i) =
        θ*log (grskRectangularRowType T i) +
          if i = 0 then (α-θ)*log (grskRectangularRowType T 0) else 0 := by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [wallTailRectangleRowParameter]
      ring
    · have hi' : i.val ≠ 0 := fun he ↦ hi (Fin.ext he)
      simp [wallTailRectangleRowParameter,hi,hi']
  unfold grskRectangularSpectralLogWeight
  simp_rw [hQ]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_bwRectangle_rowLogType,
    sum_bwRectangle_columnLogType,bwRectangle_terminalLogProduct,sum_ite_eq',
    ite_eq_left (mem_univ _),bwRectangle_firstRowLogType]
  ring

end HalfSpaceKPZ.Polymer
