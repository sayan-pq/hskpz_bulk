module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidVolume

/-! # Diagonal slice sizes for the reflected trapezoid and the rectangle -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- The number of independent trapezoid entries on lower diagonal `e`. -/
@[expose] def grskTrapezoidDiagonalLength (T m e : ℕ) : ℕ :=
  if e ≤ 2*T then min (T-m+1) ((2*T-e)/2+1) else 0

/-- The length of lower diagonal `e` in the `T+m+1` by `T−m+1` output rectangle. -/
@[expose] def grskRectangleDiagonalLength (T m e : ℕ) : ℕ :=
  min (T-m+1) (T+m+1-e)

/-- The independent trapezoid entry `(j+e,j)` is present precisely when `j` lies on the
indicated finite diagonal slice. -/
theorem mem_grskReflectedTrapezoid_iff_diagonalLength (T m e : ℕ) (hm : m ≤ T)
    (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1))
    (hp : p.1.val = p.2.val+e) :
    p ∈ grskReflectedTrapezoid (m:ℤ) ↔ p.2.val < grskTrapezoidDiagonalLength T m e := by
  have hei : e ≤ 2*T := by have h := p.1.isLt; omega
  have hle : (p.2.val:ℤ) ≤ p.1.val := by omega
  rw [grskTrapezoidDiagonalLength, ite_eq_left hei]
  simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and,lt_min_iff]
  omega

/-- Parametrize a lower trapezoid diagonal by a finite interval of column indices. -/
@[expose] def grskTrapezoidDiagonalEquiv (T m e : ℕ) (hm : m ≤ T) :
    Fin (grskTrapezoidDiagonalLength T m e) ≃
      {p : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) // p.val.val.1.val = p.val.val.2.val+e} where
  toFun j := by
    have he : e ≤ 2*T := by
      by_contra he
      have h : j.val < 0 := by simpa only [grskTrapezoidDiagonalLength,ite_eq_right he] using j.isLt
      omega
    have h : j.val < min (T-m+1) ((2*T-e)/2+1) := by
      simpa only [grskTrapezoidDiagonalLength,ite_eq_left he] using j.isLt
    rw [lt_min_iff] at h
    let p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1) :=
      (⟨j.val+e,by omega⟩, ⟨j.val,by omega⟩)
    exact ⟨⟨⟨p,by change j.val ≤ j.val+e; omega⟩,
      (mem_grskReflectedTrapezoid_iff_diagonalLength T m e hm p rfl).mpr j.isLt⟩,rfl⟩
  invFun p := ⟨p.val.val.val.2.val,
    (mem_grskReflectedTrapezoid_iff_diagonalLength T m e hm p.val.val.val p.property).mp p.val.property⟩
  left_inv j := Fin.ext rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Fin.ext p.property.symm) (Fin.ext rfl)

/-- Index all independent trapezoid coordinates by diagonal and column within that diagonal. -/
@[expose] def grskTrapezoidDiagonalCoordinates (T m : ℕ) (hm : m ≤ T) :
    GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) ≃ Σ e : Fin (2*T+1), Fin (grskTrapezoidDiagonalLength T m e.val) := by
  let f (p : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ)) : Fin (2*T+1) :=
    ⟨p.val.val.1.val-p.val.val.2.val, by have hp := p.val.val.1.isLt; omega⟩
  refine (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fun e => ?_)
  refine (show {p // f p = e} ≃
      {p : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) // p.val.val.1.val = p.val.val.2.val+e.val} from ?_).trans
    (grskTrapezoidDiagonalEquiv T m e.val hm).symm
  exact Equiv.subtypeEquivRight (by
    intro p
    have hp : p.val.val.2.val ≤ p.val.val.1.val := p.val.property
    rw [Fin.ext_iff]
    change p.val.val.1.val-p.val.val.2.val = e.val ↔ p.val.val.1.val = p.val.val.2.val+e.val
    omega)

/-- The diagonal reindexing is a change of variables with unit Jacobian in log coordinates. -/
theorem measurePreserving_grskTrapezoidDiagonalLogCoordinates (T m : ℕ) (hm : m ≤ T) :
    MeasurePreserving (fun (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) e =>
      x ((grskTrapezoidDiagonalCoordinates T m hm).symm e)) volume volume := by
  let f := grskTrapezoidDiagonalCoordinates T m hm
  convert volume_measurePreserving_piCongrLeft (fun _ => ℝ) f using 1
  funext x e
  have he := MeasurableEquiv.piCongrLeft_apply_apply f (β := fun _ => ℝ) x (f.symm e)
  rw [f.apply_symm_apply] at he
  exact he.symm

/-- The corresponding rectangle lower diagonal consists of all valid sites `(j+e,j)`. -/
theorem mem_grskRectangle_lowerDiagonal_iff (T m e j : ℕ) :
    j < grskRectangleDiagonalLength T m e ↔ j < T-m+1 ∧ j+e < T+m+1 := by
  rw [grskRectangleDiagonalLength,lt_min_iff]
  omega

/-- The rectangle and the trapezoid have equal full-length lower diagonals through `2m`. -/
theorem grsk_lowerDiagonal_common_width {T m e : ℕ} (hm : m ≤ T) (he : e ≤ 2*m) :
    grskTrapezoidDiagonalLength T m e = T-m+1 ∧ grskRectangleDiagonalLength T m e = T-m+1 := by
  rw [grskTrapezoidDiagonalLength,ite_eq_left (by omega),grskRectangleDiagonalLength,
    min_eq_left (by omega : T-m+1 ≤ (2*T-e)/2+1), min_eq_left (by omega : T-m+1 ≤ T+m+1-e)]
  exact ⟨rfl,rfl⟩

/-- Beyond the plateau, an even trapezoid diagonal has one more entry than the next odd diagonal. -/
theorem grskTrapezoidDiagonalLength_tail_even {T m s : ℕ} (hm : m ≤ T) (hs : s ≤ T-m) :
    grskTrapezoidDiagonalLength T m (2*m+2*s) = T-m-s+1 := by
  rw [grskTrapezoidDiagonalLength,ite_eq_left (by omega)]
  have h : (2*T-(2*m+2*s))/2 = T-m-s := by omega
  rw [h,min_eq_right (by omega)]

theorem grskTrapezoidDiagonalLength_tail_odd {T m s : ℕ} (hm : m ≤ T) (hs : s < T-m) :
    grskTrapezoidDiagonalLength T m (2*m+2*s+1) = T-m-s := by
  rw [grskTrapezoidDiagonalLength,ite_eq_left (by omega)]
  have h : (2*T-(2*m+2*s+1))/2+1 = T-m-s := by omega
  rw [h,min_eq_right (by omega)]

/-- The trapezoid Laplace argument uses the last entry on each even diagonal from `2m` through
`2T`. This remains true at the wall. -/
theorem grskReflectedTrapezoidCorner_last_even (T m k : ℕ) (hmk : m ≤ k) (hkT : k ≤ T) :
    let h : (k:ℤ) ∈ Finset.Icc (m:ℤ) (T:ℤ) := Finset.mem_Icc.mpr ⟨by exact_mod_cast hmk,by exact_mod_cast hkT⟩
    let p := grskLowerRepresentative (grskReflectedTrapezoidCorner (Int.natCast_nonneg m) h)
    p.val.1.val = p.val.2.val+2*k ∧ p.val.2.val+1 = grskTrapezoidDiagonalLength T m (2*k) := by
  intro h p
  let q := grskReflectedTrapezoidCorner (Int.natCast_nonneg m) h
  have hq := grskReflectedTrapezoidCorner_site (Int.natCast_nonneg m) h
  change ((q.2.val:ℤ),(q.1.val:ℤ)) = ((T:ℤ)+k,(T:ℤ)-k) at hq
  have h₁ := congrArg Prod.fst hq
  have h₂ := congrArg Prod.snd hq
  have hp : p.val.1.val = T+k ∧ p.val.2.val = T-k := by
    dsimp only [p]
    change (grskLowerRepresentative q).val.1.val = T+k ∧ (grskLowerRepresentative q).val.2.val = T-k
    unfold grskLowerRepresentative
    split_ifs with hle
    · change q.2.val ≤ q.1.val at hle
      change q.1.val = T+k ∧ q.2.val = T-k
      omega
    · change q.2.val = T+k ∧ q.1.val = T-k
      omega
  refine ⟨by omega,?_⟩
  rw [hp.2,grskTrapezoidDiagonalLength,ite_eq_left (by omega)]
  have he : (2*T-2*k)/2 = T-k := by omega
  rw [he,min_eq_right (by omega)]

end HalfSpaceKPZ.Polymer
