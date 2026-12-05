module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidStripEnergy
public import HalfSpaceKPZ.Polymer.BarraquandWangRectangleIntegral

/-! # Independent strip and decreasing-width tail coordinates -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

@[expose] def bwTailWidth (n e : ℕ) : ℕ := (2*n-(e+1))/2+1

abbrev BWTailIndex (n : ℕ) := Σ e : Fin (2*n), Fin (bwTailWidth n e.val)
abbrev BWTail (n : ℕ) := BWTailIndex n → ℝ

private theorem bwTailWidth_zero (n : ℕ) : bwTailWidth (n+1) 0 = n+1 := by
  unfold bwTailWidth
  omega

private theorem bwTailWidth_one (n : ℕ) : bwTailWidth (n+1) 1 = n+1 := by
  unfold bwTailWidth
  omega

private theorem bwTailWidth_shift (n e : ℕ) : bwTailWidth (n+1) (e+2) = bwTailWidth n e := by
  unfold bwTailWidth
  omega

private theorem bwTailIndex_eq {n : ℕ} {p q : BWTailIndex n}
    (hrow : p.1.val = q.1.val) (hcol : p.2.val = q.2.val) : p = q := by
  have he : p.1 = q.1 := Fin.ext hrow
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun e : Fin (2*n) ↦ bwTailWidth n e.val) he)).mpr hcol

/-- The first two rows after a rank drop have equal width. Removing them
leaves the same tail index at one smaller rank. -/
@[expose] def bwTailHeadIndexEquiv (n : ℕ) : BWTailIndex (n+1) ≃
    Fin (n+1) ⊕ (Fin (n+1) ⊕ BWTailIndex n) where
  toFun p := if h0 : p.1.val = 0 then
      Sum.inl ⟨p.2.val,by simpa only [h0,bwTailWidth_zero] using p.2.isLt⟩
    else if h1 : p.1.val = 1 then
      Sum.inr (Sum.inl ⟨p.2.val,by simpa only [h1,bwTailWidth_one] using p.2.isLt⟩)
    else Sum.inr (Sum.inr
      ⟨⟨p.1.val-2,by have := p.1.isLt; omega⟩,⟨p.2.val,by
        have h : p.1.val-2+2 = p.1.val := by omega
        have heq : bwTailWidth (n+1) p.1.val = bwTailWidth n (p.1.val-2) := by
          rw [← bwTailWidth_shift n (p.1.val-2),h]
        exact heq ▸ p.2.isLt⟩⟩)
  invFun
    | .inl j => ⟨0,⟨j.val,by simpa only [Fin.val_zero,bwTailWidth_zero] using j.isLt⟩⟩
    | .inr (.inl j) => ⟨⟨1,by omega⟩,⟨j.val,by simpa only [bwTailWidth_one] using j.isLt⟩⟩
    | .inr (.inr ⟨e,j⟩) => ⟨⟨e.val+2,by have := e.isLt; omega⟩,
        ⟨j.val,by simpa only [bwTailWidth_shift] using j.isLt⟩⟩
  left_inv p := by
    dsimp only
    split_ifs with h0 h1
    · exact bwTailIndex_eq h0.symm rfl
    · exact bwTailIndex_eq h1.symm rfl
    · exact bwTailIndex_eq (by dsimp; omega) rfl
  right_inv s := by
    rcases s with j | (j | ⟨e,j⟩)
    · simp
    · simp
    · have h0 : e.val+2 ≠ 0 := by omega
      have h1 : e.val+2 ≠ 1 := by omega
      simp only [dite_eq_right h0,dite_eq_right h1]
      congr 2

/-- Extract the first two independent rows of a nonempty tail. -/
@[expose] def bwTailHeadCoordinates (n : ℕ) : BWTail (n+1) ≃ᵐ
    GRSKAnchorDiag (n+1) × (GRSKAnchorDiag (n+1) × BWTail n) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwTailHeadIndexEquiv n)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))))

theorem measurePreserving_bwTailHeadCoordinates (n : ℕ) :
    MeasurePreserving (bwTailHeadCoordinates n) volume (volume.prod (volume.prod volume)) :=
  (((MeasurePreserving.id _).prod
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ BWTailIndex n ↦ ℝ))).comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ (Fin (n+1) ⊕ BWTailIndex n) ↦ ℝ))).comp
    (volume_measurePreserving_piCongrLeft _ (bwTailHeadIndexEquiv n))

private theorem bwTailHeadCoordinates_eval (n : ℕ) (x : BWTail (n+1))
    (i : Fin (n+1) ⊕ (Fin (n+1) ⊕ BWTailIndex n)) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwTailHeadIndexEquiv n) x i =
      x ((bwTailHeadIndexEquiv n).symm i) := by
  have he := MeasurableEquiv.piCongrLeft_apply_apply (bwTailHeadIndexEquiv n)
    (β := fun _ ↦ ℝ) x ((bwTailHeadIndexEquiv n).symm i)
  rw [(bwTailHeadIndexEquiv n).apply_symm_apply] at he
  exact he

theorem bwTailHeadCoordinates_first (n : ℕ) (x : BWTail (n+1)) (j : Fin (n+1)) :
    (bwTailHeadCoordinates n x).1 j = x ⟨0,⟨j.val,by
      simpa only [Fin.val_zero,bwTailWidth_zero] using j.isLt⟩⟩ := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwTailHeadIndexEquiv n) x (Sum.inl j) = _
  exact bwTailHeadCoordinates_eval n x (Sum.inl j)

theorem bwTailHeadCoordinates_second (n : ℕ) (x : BWTail (n+1)) (j : Fin (n+1)) :
    (bwTailHeadCoordinates n x).2.1 j = x ⟨⟨1,by omega⟩,⟨j.val,by
      simpa only [bwTailWidth_one] using j.isLt⟩⟩ := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwTailHeadIndexEquiv n) x (Sum.inr (Sum.inl j)) = _
  exact bwTailHeadCoordinates_eval n x (Sum.inr (Sum.inl j))

theorem bwTailHeadCoordinates_rest (n : ℕ) (x : BWTail (n+1)) (p : BWTailIndex n) :
    (bwTailHeadCoordinates n x).2.2 p =
      x ⟨⟨p.1.val+2,by have := p.1.isLt; omega⟩,⟨p.2.val,by
        simpa only [bwTailWidth_shift] using p.2.isLt⟩⟩ := by
  obtain ⟨e,j⟩ := p
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (bwTailHeadIndexEquiv n) x (Sum.inr (Sum.inr ⟨e,j⟩)) = _
  exact bwTailHeadCoordinates_eval n x (Sum.inr (Sum.inr ⟨e,j⟩))

/-- For a trapezoid with `T=m+n`, the post-strip diagonal widths
depend only on `n` and the post-strip offset. -/
theorem bwTailWidth_eq_trapezoidLength {T m e : ℕ} (hm : m ≤ T) (he : e < 2*(T-m)) :
    grskTrapezoidDiagonalLength T m (2*m+(e+1)) = bwTailWidth (T-m) e := by
  unfold grskTrapezoidDiagonalLength bwTailWidth
  rw [ite_eq_left (by omega)]
  have h : (2*T-(2*m+(e+1)))/2 = (2*(T-m)-(e+1))/2 := by omega
  rw [h,min_eq_right (by omega)]

private theorem bwTrapezoidSigmaIndex_eq {T m : ℕ}
    {p q : Σ e : Fin (2*T+1), Fin (grskTrapezoidDiagonalLength T m e.val)}
    (hrow : p.1.val = q.1.val) (hcol : p.2.val = q.2.val) : p = q := by
  have he : p.1 = q.1 := Fin.ext hrow
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun e : Fin (2*T+1) ↦ grskTrapezoidDiagonalLength T m e.val) he)).mpr hcol

/-- Separate the lower trapezoid diagonals at the end of the full-width
strip, putting that last strip diagonal into the strip itself. -/
@[expose] def bwTrapezoidStripIndexEquiv (T m : ℕ) (hm : m ≤ T) :
    (Σ e : Fin (2*T+1), Fin (grskTrapezoidDiagonalLength T m e.val)) ≃
      (Fin (2*m+1) × Fin (T-m+1)) ⊕ BWTailIndex (T-m) where
  toFun p := if he : p.1.val ≤ 2*m then
      Sum.inl (⟨p.1.val,by omega⟩,
        ⟨p.2.val,by simpa only [(grsk_lowerDiagonal_common_width hm he).1] using p.2.isLt⟩)
    else
      let e : Fin (2*(T-m)) := ⟨p.1.val-(2*m+1),by have := p.1.isLt; omega⟩
      Sum.inr ⟨e,⟨p.2.val,by
        have he' : p.1.val = 2*m+(e.val+1) := by dsimp [e]; omega
        have heq : grskTrapezoidDiagonalLength T m p.1.val = bwTailWidth (T-m) e.val := by
          rw [he',bwTailWidth_eq_trapezoidLength hm e.isLt]
        simpa only [heq] using p.2.isLt⟩⟩
  invFun
    | .inl (e,j) =>
      ⟨⟨e.val,by have := e.isLt; omega⟩,⟨j.val,by
        have he := Nat.le_of_lt_succ e.isLt
        simpa only [(grsk_lowerDiagonal_common_width hm he).1] using j.isLt⟩⟩
    | .inr ⟨e,j⟩ =>
      ⟨⟨2*m+(e.val+1),by have := e.isLt; omega⟩,⟨j.val,by
        simpa only [bwTailWidth_eq_trapezoidLength hm e.isLt] using j.isLt⟩⟩
  left_inv p := by
    dsimp only
    split_ifs with he
    · exact bwTrapezoidSigmaIndex_eq rfl rfl
    · exact bwTrapezoidSigmaIndex_eq (by dsimp; omega) rfl
  right_inv s := by
    rcases s with ⟨e,j⟩ | ⟨e,j⟩
    · simp only [dite_eq_left (Nat.le_of_lt_succ e.isLt)]
    · have he : ¬ 2*m+(e.val+1) ≤ 2*m := by omega
      simp only [dite_eq_right he]
      congr 1
      exact bwTailIndex_eq (by dsimp; omega) rfl

/-- Independent coordinates on the common strip and the strictly
post-strip staggered tail of a trapezoid. -/
@[expose] def bwTrapezoidStripCoordinates (T m : ℕ) (hm : m ≤ T) :
    (GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) ≃ᵐ BWStrip (T-m) (2*m) × BWTail (T-m) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ((grskTrapezoidDiagonalCoordinates T m hm).trans
    (bwTrapezoidStripIndexEquiv T m hm))).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))

theorem measurePreserving_bwTrapezoidStripCoordinates (T m : ℕ) (hm : m ≤ T) :
    MeasurePreserving (bwTrapezoidStripCoordinates T m hm) volume (volume.prod volume) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : (Fin (2*m+1) × Fin (T-m+1)) ⊕
    BWTailIndex (T-m) ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft _ ((grskTrapezoidDiagonalCoordinates T m hm).trans
      (bwTrapezoidStripIndexEquiv T m hm)))

private theorem bwTrapezoidStripCoordinates_eval (T m : ℕ) (hm : m ≤ T)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ)
    (i : (Fin (2*m+1) × Fin (T-m+1)) ⊕ BWTailIndex (T-m)) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ((grskTrapezoidDiagonalCoordinates T m hm).trans
      (bwTrapezoidStripIndexEquiv T m hm)) x i =
      x ((grskTrapezoidDiagonalCoordinates T m hm).symm ((bwTrapezoidStripIndexEquiv T m hm).symm i)) := by
  let E := (grskTrapezoidDiagonalCoordinates T m hm).trans (bwTrapezoidStripIndexEquiv T m hm)
  have he := MeasurableEquiv.piCongrLeft_apply_apply E (β := fun _ ↦ ℝ) x (E.symm i)
  rw [E.apply_symm_apply] at he
  exact he

private theorem bwTrapezoidValue_of_logCoordinates {T m : ℕ} (hm : m ≤ T)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ)
    (e : Fin (2*T+1)) (j : Fin (grskTrapezoidDiagonalLength T m e.val)) :
    let X := grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x))
    Real.log (bwTrapezoidValue X e.val j.val) =
      x ((grskTrapezoidDiagonalCoordinates T m hm).symm ⟨e,j⟩) := by
  intro X
  let q := (grskTrapezoidDiagonalCoordinates T m hm).symm ⟨e,j⟩
  have hq : q.val.val = bwTrapezoidSite T e.val j.val :=
    grskTrapezoidDiagonalCoordinates_symm_site T m hm e j
  rw [bwTrapezoidValue,← hq]
  change Real.log (Real.exp (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x
    (grskLowerRepresentative q.val.val))) = x q
  have hRep : grskLowerRepresentative q.val.val = q.val := by
    unfold grskLowerRepresentative
    rw [dite_eq_left q.val.property]
  rw [Real.log_exp,hRep]
  simp only [grskTrapezoidPadLogCoordinates,dite_eq_left q.property]

theorem bwTrapezoidStripCoordinates_strip (T m : ℕ) (hm : m ≤ T)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) (e : Fin (2*m+1)) (j : Fin (T-m+1)) :
    let X := grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x))
    (bwTrapezoidStripCoordinates T m hm x).1 (e,j) = Real.log (bwTrapezoidValue X e.val j.val) := by
  intro X
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ((grskTrapezoidDiagonalCoordinates T m hm).trans
    (bwTrapezoidStripIndexEquiv T m hm)) x (Sum.inl (e,j)) = _
  rw [bwTrapezoidStripCoordinates_eval]
  exact (bwTrapezoidValue_of_logCoordinates hm x _ _).symm

theorem bwTrapezoidStripCoordinates_tail (T m : ℕ) (hm : m ≤ T)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) (p : BWTailIndex (T-m)) :
    let X := grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x))
    (bwTrapezoidStripCoordinates T m hm x).2 p =
      Real.log (bwTrapezoidValue X (2*m+(p.1.val+1)) p.2.val) := by
  intro X
  obtain ⟨e,j⟩ := p
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ((grskTrapezoidDiagonalCoordinates T m hm).trans
    (bwTrapezoidStripIndexEquiv T m hm)) x (Sum.inr ⟨e,j⟩) = _
  rw [bwTrapezoidStripCoordinates_eval]
  exact (bwTrapezoidValue_of_logCoordinates hm x _ _).symm

end HalfSpaceKPZ.Polymer
