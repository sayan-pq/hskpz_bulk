module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidDensity
public import HalfSpaceKPZ.Polymer.BarraquandWangDiagonalSlicing

/-! # Reciprocal edge energy in the lower trapezoid's diagonal coordinates -/

noncomputable section

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

abbrev BWTrapezoidArray (T : ℕ) := GRSKRectangle ((2*(T:ℤ)).toNat+1) ((2*(T:ℤ)).toNat+1)

/-- The site of column `j` on lower diagonal `e`. For a column in the
diagonal's length both coordinates are in bounds. -/
@[expose] def bwTrapezoidSite (T e j : ℕ) : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1) :=
  (⟨min (j+e) (2*T),by have := Nat.min_le_right (j+e) (2*T); omega⟩,
   ⟨min j (2*T),by have := Nat.min_le_right j (2*T); omega⟩)

theorem bwTrapezoid_length_iff {T m e j : ℕ} :
    j < grskTrapezoidDiagonalLength T m e ↔ j < T-m+1 ∧ 2*j+e ≤ 2*T := by
  unfold grskTrapezoidDiagonalLength
  split_ifs with he
  · rw [lt_min_iff]
    omega
  · omega

theorem bwTrapezoid_length_pos {T m e : ℕ} (he : e ≤ 2*T) :
    0 < grskTrapezoidDiagonalLength T m e :=
  bwTrapezoid_length_iff.mpr ⟨Nat.zero_lt_succ _,by omega⟩

theorem bwTrapezoidSite_values {T e j : ℕ} (hj : j+e ≤ 2*T) :
    (bwTrapezoidSite T e j).1.val = j+e ∧ (bwTrapezoidSite T e j).2.val = j := by
  have hj' : j ≤ 2*T := by omega
  simp [bwTrapezoidSite,min_eq_left hj,min_eq_left hj']

theorem bwTrapezoidSite_mem {T m e j : ℕ} (hm : m ≤ T)
    (hj : j < grskTrapezoidDiagonalLength T m e) :
    bwTrapezoidSite T e j ∈ grskReflectedTrapezoid (m:ℤ) := by
  have h := (bwTrapezoid_length_iff.mp hj).2
  have hp := bwTrapezoidSite_values (T := T) (e := e) (j := j) (by omega)
  apply (mem_grskReflectedTrapezoid_iff_diagonalLength T m e hm _ (by omega)).mpr
  rwa [hp.2]

theorem grskTrapezoidDiagonalEquiv_site (T m e : ℕ) (hm : m ≤ T)
    (j : Fin (grskTrapezoidDiagonalLength T m e)) :
    (grskTrapezoidDiagonalEquiv T m e hm j).val.val.val = bwTrapezoidSite T e j.val := by
  have hj := (bwTrapezoid_length_iff.mp j.isLt).2
  have hp := bwTrapezoidSite_values (T := T) (e := e) (j := j.val) (by omega)
  exact Prod.ext (Fin.ext hp.1.symm) (Fin.ext hp.2.symm)

theorem grskTrapezoidDiagonalCoordinates_symm_site (T m : ℕ) (hm : m ≤ T)
    (e : Fin (2*T+1)) (j : Fin (grskTrapezoidDiagonalLength T m e.val)) :
    ((grskTrapezoidDiagonalCoordinates T m hm).symm ⟨e,j⟩).val.val = bwTrapezoidSite T e.val j.val := by
  change (grskTrapezoidDiagonalEquiv T m e.val hm j).val.val.val = _
  exact grskTrapezoidDiagonalEquiv_site T m e.val hm j

@[expose] def bwTrapezoidValue {T : ℕ} (X : BWTrapezoidArray T) (e j : ℕ) : ℝ :=
  (X (bwTrapezoidSite T e j)).val

private theorem bwTrapezoidSite_prevNorth {T e j : ℕ} (hj : j+e+1 ≤ 2*T) :
    (previousIndex (bwTrapezoidSite T (e+1) j).1,(bwTrapezoidSite T (e+1) j).2) =
      bwTrapezoidSite T e j := by
  have hp := bwTrapezoidSite_values (T := T) (e := e+1) (j := j) (by omega)
  have hq := bwTrapezoidSite_values (T := T) (e := e) (j := j) (by omega)
  apply Prod.ext <;> apply Fin.ext
  · change (bwTrapezoidSite T (e+1) j).1.val-1 = _
    omega
  · exact hp.2.trans hq.2.symm

private theorem bwTrapezoidSite_prevWest {T e j : ℕ} (hj : j+e+1 ≤ 2*T) :
    ((bwTrapezoidSite T e (j+1)).1,previousIndex (bwTrapezoidSite T e (j+1)).2) =
      bwTrapezoidSite T (e+1) j := by
  have hp := bwTrapezoidSite_values (T := T) (e := e) (j := j+1) (by omega)
  have hq := bwTrapezoidSite_values (T := T) (e := e+1) (j := j) (by omega)
  apply Prod.ext <;> apply Fin.ext
  · exact hp.1.trans ((by omega : j+1+e = j+(e+1)).trans hq.1.symm)
  · change (bwTrapezoidSite T e (j+1)).2.val-1 = _
    omega

private theorem grskIncoming_symmetric {N : ℕ} (X : GRSKRectangle N N) (hX : grskTranspose X = X)
    (p : Fin N × Fin N) :
    grskIncoming X p.swap.1 p.swap.2 / (X p.swap).val = grskIncoming X p.1 p.2 / (X p).val := by
  rcases p with ⟨i,j⟩
  have hswap (i j : Fin N) : X (j,i) = X (i,j) := congrFun hX (i,j)
  change grskIncoming X j i / (X (j,i)).val = grskIncoming X i j / (X (i,j)).val
  rw [hswap i j]
  congr 1
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
    simp only [grskIncoming,hi,hj,ite_true,ite_false]
  · rw [hswap i (previousIndex j)]
  · rw [hswap (previousIndex i) j]
  · rw [hswap i (previousIndex j),hswap (previousIndex i) j,add_comm]

private def bwTrapezoidNorth {T : ℕ} (X : BWTrapezoidArray T) (e j : ℕ) : ℝ :=
  if e = 0 then 0 else bwTrapezoidValue X (e-1) j / bwTrapezoidValue X e j

private def bwTrapezoidWest {T : ℕ} (X : BWTrapezoidArray T) (e j : ℕ) : ℝ :=
  if j = 0 then 0 else bwTrapezoidValue X (e+1) (j-1) / bwTrapezoidValue X e j

private theorem bwTrapezoidHalfIncoming {T m e j : ℕ}
    (X : BWTrapezoidArray T) (hX : grskTranspose X = X)
    (hj : j < grskTrapezoidDiagonalLength T m e) :
    let p := bwTrapezoidSite T e j
    let q : GRSKLowerIndex ((2*(T:ℤ)).toNat+1) := ⟨p,by
      have hb := (bwTrapezoid_length_iff.mp hj).2
      have hp := bwTrapezoidSite_values (T := T) (e := e) (j := j) (by omega)
      change p.2.val ≤ p.1.val
      dsimp only [p]
      omega⟩
    grskSymmetricScale q * (grskIncoming X p.1 p.2 / (X p).val) =
      (if e = 0 ∧ j = 0 then 1/(2*bwTrapezoidValue X 0 0) else 0) +
        bwTrapezoidNorth X e j + bwTrapezoidWest X e j := by
  intro p q
  have hb := (bwTrapezoid_length_iff.mp hj).2
  have hp : p.1.val = j+e ∧ p.2.val = j :=
    bwTrapezoidSite_values (T := T) (e := e) (j := j) (by omega)
  have hdiag : p.1 = p.2 ↔ e = 0 := by rw [Fin.ext_iff,hp.1,hp.2]; omega
  have hNW : p.1.val = 0 ↔ e = 0 ∧ j = 0 := by rw [hp.1]; omega
  have hW : p.2.val = 0 ↔ j = 0 := by rw [hp.2]
  have hPrevN (he : e ≠ 0) : (previousIndex p.1,p.2) = bwTrapezoidSite T (e-1) j := by
    have h := bwTrapezoidSite_prevNorth (T := T) (e := e-1) (j := j) (by omega)
    simpa only [show e-1+1 = e by omega,p] using h
  have hPrevW (hj0 : j ≠ 0) : (p.1,previousIndex p.2) = bwTrapezoidSite T (e+1) (j-1) := by
    have h := bwTrapezoidSite_prevWest (T := T) (e := e) (j := j-1) (by omega)
    simpa only [show j-1+1 = j by omega,p] using h
  change (if p.1 = p.2 then 1/2 else 1 : ℝ) *
    (grskIncoming X p.1 p.2 / (X p).val) = _
  simp only [hdiag,grskIncoming,bwTrapezoidNorth,bwTrapezoidWest,bwTrapezoidValue,hNW,hW]
  by_cases he : e = 0 <;> by_cases hj0 : j = 0
  · subst e; subst j
    simp only [true_and,ite_true,add_zero]
    ring
  · have hsame : (X (previousIndex p.1,p.2)).val = (X (p.1,previousIndex p.2)).val := by
      have hh : p.1 = p.2 := hdiag.mpr he
      have hs (i k : Fin ((2*(T:ℤ)).toNat+1)) :
          X (i,k) = X (k,i) := congrFun hX (k,i)
      rw [hh,hs (previousIndex p.2) p.2]
    simp only [he,hj0,and_false,ite_true,ite_false,zero_add]
    rw [hsame,hPrevW hj0]
    subst e
    dsimp only [p]
    ring
  · simp only [he,hj0,false_and,ite_true,ite_false,one_mul,zero_add,add_zero]
    rw [hPrevN he,hj0]
    congr 2
    exact congrArg (fun j ↦ X (bwTrapezoidSite T e j)) hj0
  · simp only [he,hj0,false_and,ite_false,one_mul,zero_add]
    rw [hPrevN he,hPrevW hj0,add_div]

/-- Edge interactions between consecutive lower trapezoid diagonals.
The two ranges distinguish north edges from west edges at a width drop. -/
@[expose] def bwTrapezoidSliceEnergy {T : ℕ} (m : ℕ) (X : BWTrapezoidArray T) (e : ℕ) : ℝ :=
  (∑ j ∈ range (grskTrapezoidDiagonalLength T m (e+1)),
    bwTrapezoidValue X e j / bwTrapezoidValue X (e+1) j) +
  (∑ j ∈ range (grskTrapezoidDiagonalLength T m e-1),
    bwTrapezoidValue X (e+1) j / bwTrapezoidValue X e (j+1))

/-- Half the reciprocal energy on the reflected trapezoid is one half
of the northwest reciprocal plus the interactions of adjacent lower diagonals. -/
theorem grskEnergyOn_bwTrapezoid_split {T m : ℕ} (hm : m ≤ T)
    (X : BWTrapezoidArray T) (hX : grskTranspose X = X) :
    grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) X / 2 =
      1/(2*bwTrapezoidValue X 0 0) + ∑ e ∈ range (2*T), bwTrapezoidSliceEnergy m X e := by
  let W (e j : ℕ) := bwTrapezoidWest X e j
  let N (e j : ℕ) := bwTrapezoidNorth X e j
  let C (e j : ℕ) := if e = 0 ∧ j = 0 then 1/(2*bwTrapezoidValue X 0 0) else 0
  let L := grskTrapezoidDiagonalLength T m
  let K (p : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ)) :=
    grskSymmetricScale p.val * (grskIncoming X p.val.val.1 p.val.val.2 / (X p.val.val).val)
  have hK : grskEnergyOn (grskReflectedTrapezoid (m:ℤ)) X / 2 = ∑ p, K p := by
    exact (sum_lower_ideal_scale (grskReflectedTrapezoid (m:ℤ))
      mem_grskReflectedTrapezoid_swap _ (grskIncoming_symmetric X hX)).symm
  rw [hK,← Equiv.sum_comp (grskTrapezoidDiagonalCoordinates T m hm).symm K,Fintype.sum_sigma]
  have he (e : Fin (2*T+1)) (j : Fin (L e.val)) :
      K ((grskTrapezoidDiagonalCoordinates T m hm).symm ⟨e,j⟩) =
        C e.val j.val+N e.val j.val+W e.val j.val := by
    unfold K
    have hsite := grskTrapezoidDiagonalCoordinates_symm_site T m hm e j
    have hhalf := bwTrapezoidHalfIncoming X hX j.isLt
    simp only at hhalf
    have hscale :
        grskSymmetricScale (((grskTrapezoidDiagonalCoordinates T m hm).symm ⟨e,j⟩).val) =
          (if (bwTrapezoidSite T e.val j.val).1 = (bwTrapezoidSite T e.val j.val).2 then 1/2 else 1 : ℝ) := by
      unfold grskSymmetricScale
      rw [hsite]
    rw [hscale,hsite]
    exact hhalf
  have he' (e : Fin (2*T+1)) :
      (∑ j : Fin (L e.val), K ((grskTrapezoidDiagonalCoordinates T m hm).symm ⟨e,j⟩)) =
        ∑ j ∈ range (L e.val), (C e.val j+N e.val j+W e.val j) := by
    calc
      _ = ∑ j : Fin (L e.val), (C e.val j.val+N e.val j.val+W e.val j.val) :=
        sum_congr rfl (fun j _ ↦ he e j)
      _ = _ := Fin.sum_univ_eq_sum_range (fun j ↦ C e.val j+N e.val j+W e.val j) _
  have hsum :
      (∑ e : Fin (2*T+1), ∑ j : Fin (L e.val),
        K ((grskTrapezoidDiagonalCoordinates T m hm).symm ⟨e,j⟩)) =
        ∑ e : Fin (2*T+1), ∑ j ∈ range (L e.val), (C e.val j+N e.val j+W e.val j) :=
    sum_congr rfl (fun e _ ↦ he' e)
  change (∑ e : Fin (2*T+1), ∑ j : Fin (L e.val),
      K ((grskTrapezoidDiagonalCoordinates T m hm).symm ⟨e,j⟩)) = _
  rw [hsum]
  rw [Fin.sum_univ_eq_sum_range (fun e ↦ ∑ j ∈ range (L e), (C e j+N e j+W e j))]
  simp_rw [Finset.sum_add_distrib]
  have hC : (∑ e ∈ range (2*T+1), ∑ j ∈ range (L e), C e j) =
      1/(2*bwTrapezoidValue X 0 0) := by
    rw [Finset.sum_range_succ']
    have hz : (∑ e ∈ range (2*T), ∑ j ∈ range (L (e+1)), C (e+1) j) = 0 := by
      simp [C]
    rw [hz,zero_add]
    have hL := bwTrapezoid_length_pos (T := T) (m := m) (e := 0) (by omega)
    change 0 < L 0 at hL
    rw [show L 0 = (L 0-1)+1 by omega,Finset.sum_range_succ']
    simp [C]
  have hN : (∑ e ∈ range (2*T+1), ∑ j ∈ range (L e), N e j) =
      ∑ e ∈ range (2*T), ∑ j ∈ range (L (e+1)),
        bwTrapezoidValue X e j / bwTrapezoidValue X (e+1) j := by
    rw [Finset.sum_range_succ']
    simp [N,bwTrapezoidNorth]
  have hW : (∑ e ∈ range (2*T+1), ∑ j ∈ range (L e), W e j) =
      ∑ e ∈ range (2*T), ∑ j ∈ range (L e-1),
        bwTrapezoidValue X (e+1) j / bwTrapezoidValue X e (j+1) := by
    rw [Finset.sum_range_succ]
    have hLlast : L (2*T) = 1 := by simp [L,grskTrapezoidDiagonalLength]
    simp only [hLlast,sum_range_one,W,bwTrapezoidWest,ite_true,add_zero]
    refine sum_congr rfl (fun e he ↦ ?_)
    have hL := bwTrapezoid_length_pos (T := T) (m := m) (e := e) (by have := mem_range.mp he; omega)
    change 0 < L e at hL
    conv_lhs => rw [show L e = (L e-1)+1 by omega,Finset.sum_range_succ']
    simp
  rw [hC,hN,hW]
  unfold bwTrapezoidSliceEnergy
  rw [Finset.sum_add_distrib]
  abel

end HalfSpaceKPZ.Polymer
