module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidStripEnergy
public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleProfiles
public import HalfSpaceKPZ.Polymer.BarraquandWangBoundaryFactorization

/-! # Baxter and Givental factors in the reflected trapezoid -/

noncomputable section

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The native logarithms of a diagonal with the width specified by the caller. -/
@[expose] def bwTrapezoidDiagonalLog {T : ℕ} (X : BWTrapezoidArray T) (e w : ℕ) :
    Fin w → ℝ := fun j ↦ log (bwTrapezoidValue X e j.val)

private theorem bwTrapezoid_exp_neg_diag {T : ℕ} (X : BWTrapezoidArray T)
    (e w : ℕ) (i : Fin w) :
    exp (-bwTrapezoidDiagonalLog X e w i) = (bwTrapezoidValue X e i.val)⁻¹ := by
  unfold bwTrapezoidDiagonalLog bwTrapezoidValue
  rw [exp_neg,exp_log (X _).property]

/-- An equal-width trapezoid edge is the same Baxter factor as a rectangular
strip edge, including the full abelian character. -/
theorem bwTrapezoid_sameWidthLink {T m e n : ℕ} (X : BWTrapezoidArray T)
    (he : grskTrapezoidDiagonalLength T m e = n+1)
    (he' : grskTrapezoidDiagonalLength T m (e+1) = n+1) (p : ℝ) :
    bwStripLink p (bwTrapezoidDiagonalLog X e (n+1)) (bwTrapezoidDiagonalLog X (e+1) (n+1)) =
      Complex.exp ((p*((∑ i, bwTrapezoidDiagonalLog X e (n+1) i) -
        ∑ i, bwTrapezoidDiagonalLog X (e+1) (n+1) i)-bwTrapezoidSliceEnergy m X e:ℝ):ℂ) := by
  let x := bwTrapezoidDiagonalLog X e (n+1)
  let y := bwTrapezoidDiagonalLog X (e+1) (n+1)
  unfold bwStripLink whittakerBaxterKernel whittakerLogCoordinates
  change Complex.exp ((p:ℂ)*((∑ i, log (exp (-y i)))-(∑ i, log (exp (-x i))):ℝ) -
    ((∑ i, (exp (-y i)/exp (-x i) + if i.val = 0 then 0 else
      exp (-x i)/exp (-y (previousIndex i)))):ℝ)) = _
  have hN :
      (∑ i : Fin (n+1), exp (-y i)/exp (-x i)) =
        ∑ j ∈ range (n+1), bwTrapezoidValue X e j / bwTrapezoidValue X (e+1) j := by
    simp only [x,y,bwTrapezoid_exp_neg_diag,inv_div_inv]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ bwTrapezoidValue X e j / bwTrapezoidValue X (e+1) j) _
  have hW :
      (∑ i : Fin (n+1), if i.val = 0 then 0 else exp (-x i)/exp (-y (previousIndex i))) =
        ∑ j ∈ range n, bwTrapezoidValue X (e+1) j / bwTrapezoidValue X e (j+1) := by
    rw [Fin.sum_univ_succ]
    simp only [x,y,bwTrapezoid_exp_neg_diag,inv_div_inv,Fin.val_zero,ite_true,zero_add,
      Fin.val_succ,Nat.succ_ne_zero,ite_false]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ bwTrapezoidValue X (e+1) j / bwTrapezoidValue X e (j+1)) _
  rw [sum_add_distrib,hN,hW]
  simp only [bwTrapezoidSliceEnergy,he,he',Nat.add_sub_cancel,log_exp,sum_neg_distrib,x,y]
  congr 1
  push_cast
  ring

/-- A one-unit width drop is precisely a Givental rank link between the
reciprocal vectors. -/
theorem bwTrapezoid_rankLink {T m e n : ℕ} (X : BWTrapezoidArray T)
    (he : grskTrapezoidDiagonalLength T m e = n+1)
    (he' : grskTrapezoidDiagonalLength T m (e+1) = n) (a : ℝ) :
    whittakerGiventalLink (a:ℂ)
      (whittakerLogCoordinates (fun i ↦ -bwTrapezoidDiagonalLog X e (n+1) i))
      (whittakerLogCoordinates (fun i ↦ -bwTrapezoidDiagonalLog X (e+1) n i)) =
      Complex.exp (((-a)*((∑ i, bwTrapezoidDiagonalLog X e (n+1) i) -
        ∑ i, bwTrapezoidDiagonalLog X (e+1) n i)-bwTrapezoidSliceEnergy m X e:ℝ):ℂ) := by
  let x := bwTrapezoidDiagonalLog X e (n+1)
  let y := bwTrapezoidDiagonalLog X (e+1) n
  unfold whittakerGiventalLink whittakerLogCoordinates
  change Complex.exp ((a:ℂ)*((∑ i, log (exp (-x i)))-(∑ i, log (exp (-y i))):ℝ) -
    ((∑ i : Fin n, (exp (-y i)/exp (-x i.castSucc) + exp (-x i.succ)/exp (-y i))):ℝ)) = _
  have hN :
      (∑ i : Fin n, exp (-y i)/exp (-x i.castSucc)) =
        ∑ j ∈ range n, bwTrapezoidValue X e j / bwTrapezoidValue X (e+1) j := by
    simp only [x,y,bwTrapezoid_exp_neg_diag,inv_div_inv,Fin.val_castSucc]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ bwTrapezoidValue X e j / bwTrapezoidValue X (e+1) j) _
  have hW :
      (∑ i : Fin n, exp (-x i.succ)/exp (-y i)) =
        ∑ j ∈ range n, bwTrapezoidValue X (e+1) j / bwTrapezoidValue X e (j+1) := by
    simp only [x,y,bwTrapezoid_exp_neg_diag,inv_div_inv,Fin.val_succ]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ bwTrapezoidValue X (e+1) j / bwTrapezoidValue X e (j+1)) _
  rw [sum_add_distrib,hN,hW]
  simp only [bwTrapezoidSliceEnergy,he,he',Nat.add_sub_cancel,log_exp,sum_neg_distrib,x,y]
  congr 1
  push_cast
  ring

/-- A maximal lower diagonal product is the sum of its native log coordinates. -/
theorem bwTrapezoid_diagonalLogProductAt {T : ℕ} (X : BWTrapezoidArray T)
    (e w : ℕ) (h : e+w ≤ 2*T) :
    grskDiagonalLogProductAt X (e+w) w =
      ∑ j, bwTrapezoidDiagonalLog X e (w+1) j := by
  have hr : e+w < (2*(T:ℤ)).toNat+1 := by omega
  have hc : w < (2*(T:ℤ)).toNat+1 := by omega
  unfold grskDiagonalLogProductAt grskDiagonalProduct
  simp only [dite_eq_left hr,dite_eq_left hc,min_eq_right (Nat.le_add_left w e)]
  rw [log_prod (fun _ _ ↦ (X _).property.ne'),← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (w+1)))]
  apply sum_congr rfl
  intro j _
  unfold bwTrapezoidDiagonalLog bwTrapezoidValue
  congr 2
  have hj := j.isLt
  have hs := bwTrapezoidSite_values (T := T) (e := e) (j := j.val) (by omega)
  apply congrArg X
  apply Prod.ext <;> apply Fin.ext
  · change e+w-(Fin.rev j).val = _
    rw [hs.1,Fin.val_rev]
    omega
  · change w-(Fin.rev j).val = _
    rw [hs.2,Fin.val_rev]
    omega

end HalfSpaceKPZ.Polymer
