module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidLinks

/-! # The two boundary characters and terminal potentials in diagonal coordinates -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

@[expose] def bwTrapezoidDiagonalLogSum {T : ℕ} (X : BWTrapezoidArray T) (e w : ℕ) : ℝ :=
  ∑ j, bwTrapezoidDiagonalLog X e w j

/-- The scalar type character on actual swept output in the full-width
initial diagonal and the alternating terminal diagonals. -/
theorem grskTrapezoidLogType_eq_bwDiagonalLogSum {T m : ℕ} (hm : m ≤ T)
    (W : BWTrapezoidArray T) (hW : grskTranspose W = W) :
    let X := grskSweep (grskReflectedTrapezoidOrder (T:ℤ) (m:ℤ)) W
    grskTrapezoidLogType (T:ℤ) (m:ℤ) X =
      2*((∑ k ∈ range (T-m+1), bwTrapezoidDiagonalLogSum X (2*m+2*k) (T-m-k+1)) -
        (∑ k ∈ range (T-m), bwTrapezoidDiagonalLogSum X (2*m+2*k+1) (T-m-k))) -
        bwTrapezoidDiagonalLogSum X 0 (T-m+1) := by
  intro X
  rw [grskTrapezoid_total_logType_eq_boundary_diagonals hm W hW]
  have hM : grskDiagonalLogProductAt X (T-m) (T-m) = bwTrapezoidDiagonalLogSum X 0 (T-m+1) := by
    simpa only [zero_add,bwTrapezoidDiagonalLogSum] using
      bwTrapezoid_diagonalLogProductAt X 0 (T-m) (by omega)
  have hE : (∑ j ∈ range (T-m+1), grskDiagonalLogProductAt X (2*T-j) j) =
      ∑ k ∈ range (T-m+1), bwTrapezoidDiagonalLogSum X (2*m+2*k) (T-m-k+1) := by
    rw [← sum_range_reflect (fun j ↦ grskDiagonalLogProductAt X (2*T-j) j)]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [show T-m+1-1-k = T-m-k by omega,
      show 2*T-(T-m-k) = (2*m+2*k)+(T-m-k) by omega]
    exact bwTrapezoid_diagonalLogProductAt X _ _ (by omega)
  have hO : (∑ j ∈ range (T-m), grskDiagonalLogProductAt X (2*T-j-1) j) =
      ∑ k ∈ range (T-m), bwTrapezoidDiagonalLogSum X (2*m+2*k+1) (T-m-k) := by
    rw [← sum_range_reflect (fun j ↦ grskDiagonalLogProductAt X (2*T-j-1) j)]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [show 2*T-(T-m-1-k)-1 = (2*m+2*k+1)+(T-m-1-k) by omega,
      show T-m-k = T-m-1-k+1 by omega]
    exact bwTrapezoid_diagonalLogProductAt X _ _ (by omega)
  rw [hM,hE,hO]

/-- The alternating diagonal type used in the boundary density is exactly
the alternating type of the initial lower diagonal. -/
theorem grskAlternatingLog_eq_bwTrapezoid {T m : ℕ} (hm : m ≤ T) (X : BWTrapezoidArray T) :
    grskAlternatingLog X (grskReflectedTrapezoidLastDiagonal
      (T := (T:ℤ)) (m := (m:ℤ)) (Int.natCast_nonneg m) (by exact_mod_cast hm)) =
      grskAlternatingLog (grskAnchorDiagArray (bwTrapezoidDiagonalLog X 0 (T-m+1))) (Fin.last (T-m)) := by
  let r := grskReflectedTrapezoidLastDiagonal
    (T := (T:ℤ)) (m := (m:ℤ)) (Int.natCast_nonneg m) (by exact_mod_cast hm)
  have hr : r.val = T-m := by
    change ((T:ℤ)-(m:ℤ)).toNat = T-m
    omega
  unfold grskAlternatingLog
  change (∑ k ∈ range (r.val+1), (-1:ℝ)^k*log (X (grskDiagonalCell r r k)).val) = _
  rw [hr]
  refine sum_congr rfl (fun k hk ↦ ?_)
  have hk' := mem_range.mp hk
  let j : Fin (T-m+1) := ⟨T-m-k,by omega⟩
  have h1 : grskDiagonalCell r r k = bwTrapezoidSite T 0 j.val := by
    have hp := bwTrapezoidSite_values (T := T) (e := 0) (j := j.val) (by dsimp [j]; omega)
    apply Prod.ext <;> apply Fin.ext
    · change r.val-k = _
      rw [hr,hp.1]
      rfl
    · change r.val-k = _
      rw [hr,hp.2]
  have h2 : grskDiagonalCell (Fin.last (T-m)) (Fin.last (T-m)) k = (j,j) := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  rw [h1,h2]
  simp only [grskAnchorDiagArray,expArray,log_exp]
  rfl

/-- The Laplace argument of the actual finite model uses the final
column of each even diagonal after the full-width strip. -/
theorem grskTrapezoidCornerSum_eq_bwTrapezoid {T m : ℕ} (hm : m ≤ T)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) :
    let X := grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x))
    grskTrapezoidCornerSum (T := (T:ℤ)) (Int.natCast_nonneg m) x =
      2*∑ k ∈ range (T-m+1), bwTrapezoidValue X (2*m+2*k) (T-m-k) := by
  intro X
  unfold grskTrapezoidCornerSum
  congr 1
  rw [Finset.attach_eq_univ]
  let E : {k : ℤ // k ∈ Icc (m:ℤ) (T:ℤ)} ≃ Fin (T-m+1) :=
    { toFun := fun k ↦ ⟨(k.val-(m:ℤ)).toNat,by have := mem_Icc.mp k.property; omega⟩
      invFun := fun k ↦ ⟨(m:ℤ)+k.val,mem_Icc.mpr (by have := k.isLt; omega)⟩
      left_inv := fun k ↦ Subtype.ext (by have := mem_Icc.mp k.property; dsimp; omega)
      right_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega) }
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv E
  intro k
  let P := grskTrapezoidTerminalIndex (T := (T:ℤ)) (m := (m:ℤ)) (Int.natCast_nonneg m) k.property
  let a := (E k).val
  have ha : (k.val:ℤ) = (m:ℤ)+a := by
    have := mem_Icc.mp k.property
    dsimp [a,E]
    omega
  have hak : a ≤ T-m := Nat.le_of_lt_succ (E k).isLt
  let q := grskReflectedTrapezoidCorner (Int.natCast_nonneg m) k.property
  have hq := grskReflectedTrapezoidCorner_site (Int.natCast_nonneg m) k.property
  change ((q.2.val:ℤ),(q.1.val:ℤ)) = ((T:ℤ)+k.val,(T:ℤ)-k.val) at hq
  have h₁ := congrArg Prod.fst hq
  have h₂ := congrArg Prod.snd hq
  have hp : P.val.val.1.val = T+m+a ∧ P.val.val.2.val = T-m-a := by
    change (grskLowerRepresentative q).val.1.val = T+m+a ∧
      (grskLowerRepresentative q).val.2.val = T-m-a
    unfold grskLowerRepresentative
    split_ifs with hle
    · change q.2.val ≤ q.1.val at hle
      change q.1.val = T+m+a ∧ q.2.val = T-m-a
      omega
    · change q.2.val = T+m+a ∧ q.1.val = T-m-a
      omega
  have hs : P.val.val = bwTrapezoidSite T (2*m+2*a) (T-m-a) := by
    have hp := bwTrapezoidSite_values (T := T) (e := 2*m+2*a) (j := T-m-a) (by omega)
    apply Prod.ext <;> apply Fin.ext <;> omega
  change exp (x P) = bwTrapezoidValue X (2*m+2*a) (T-m-a)
  rw [bwTrapezoidValue,← hs]
  change exp (x P) =
    exp (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x (grskLowerRepresentative P.val.val))
  rw [show grskLowerRepresentative P.val.val = P.val by
    unfold grskLowerRepresentative
    rw [dite_eq_left P.val.property]]
  simp only [grskTrapezoidPadLogCoordinates,dite_eq_left P.property]

end HalfSpaceKPZ.Polymer
