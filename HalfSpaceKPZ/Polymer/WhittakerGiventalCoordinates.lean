module

public import HalfSpaceKPZ.Polymer.WhittakerOddBoundaryTransform

/-! # Diagonal rank links inside the triangular gRSK pattern -/

noncomputable section

public section

open MeasureTheory Finset

namespace HalfSpaceKPZ.Polymer

/-- Delete the outer diagonal of a lower square pattern by shifting its row indices. -/
@[expose] def grskDeleteOuterDiagonal {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) : GRSKRectangle n n :=
  fun p ↦ T (p.1.succ,p.2.castSucc)

@[expose] def grskStrictLowerShiftEquiv (n : ℕ) :
    GRSKLowerIndex n ≃ GRSKStrictLowerIndex (n+1) where
  toFun p := ⟨(p.val.1.succ,p.val.2.castSucc),by
    change p.val.2.val < p.val.1.val+1
    have := p.property
    omega⟩
  invFun p := by
    have h₁ : p.val.1.val ≠ 0 := by have := p.property; omega
    refine ⟨((previousIndex p.val.1).castLT (by
        simp only [previousIndex]; have := p.val.1.isLt; omega),
      p.val.2.castLT (by have := p.property; have := p.val.1.isLt; omega)),?_⟩
    change p.val.2.val ≤ p.val.1.val-1
    have := p.property
    omega
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp [previousIndex]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simp only [Fin.val_succ,Fin.val_castLT,previousIndex]
      have := p.property
      omega
    · rfl

private abbrev GRSKWestIndex (n : ℕ) := {p : Fin n × Fin n // p.2 ≤ p.1 ∧ p.2.val ≠ 0}

private def grskWestShiftEquiv (n : ℕ) : GRSKLowerIndex n ≃ GRSKWestIndex (n+1) where
  toFun p := ⟨(p.val.1.succ,p.val.2.succ),by
    have h := p.property
    exact ⟨by change p.val.2.val+1 ≤ p.val.1.val+1; omega,by simp⟩⟩
  invFun p := by
    have h₁ : p.val.1.val ≠ 0 := by have := p.property; omega
    have h₂ : p.val.2.val ≠ 0 := p.property.2
    refine ⟨((previousIndex p.val.1).castLT (by simp only [previousIndex]; have := p.val.1.isLt; omega),
      (previousIndex p.val.2).castLT (by simp only [previousIndex]; have := p.val.2.isLt; omega)),?_⟩
    change p.val.2.val-1 ≤ p.val.1.val-1
    have := p.property.1
    omega
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp [previousIndex]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_succ,Fin.val_castLT,previousIndex]
    · have := p.property
      omega
    · have := p.property
      omega

private def grskStrictWestEquiv (n : ℕ) : GRSKStrictLowerIndex n ≃ GRSKWestIndex n where
  toFun p := ⟨(p.val.1,⟨p.val.2.val+1,by
    have := p.property
    omega⟩),by
      change p.val.2.val+1 ≤ p.val.1.val ∧ p.val.2.val+1 ≠ 0
      have := p.property
      omega⟩
  invFun p := ⟨(p.val.1,previousIndex p.val.2),by
    change p.val.2.val-1 < p.val.1.val
    have := p.property
    omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp only [previousIndex]
      have := p.property
      omega
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp only [previousIndex]
      have := p.property
      omega

private theorem grskLowerEnergy_edge_sums {n : ℕ} (T : GRSKRectangle n n) :
    grskLowerEnergy T =
      (∑ p : GRSKStrictLowerIndex n, (T (previousIndex p.val.1,p.val.2)).val/(T p.val).val) +
      (∑ p : GRSKWestIndex n, (T (p.val.1,previousIndex p.val.2)).val/(T p.val).val) := by
  unfold grskLowerEnergy grskLowerIncoming
  simp_rw [add_div,ite_div,zero_div,Finset.sum_add_distrib,← Finset.sum_filter]
  simp_rw [← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

private def grskLowerSplitEquiv (n : ℕ) :
    Fin n ⊕ GRSKStrictLowerIndex n ≃ GRSKLowerIndex n where
  toFun
    | .inl i => ⟨(i,i),le_rfl⟩
    | .inr p => ⟨p.val,p.property.le⟩
  invFun p := if h : p.val.1 = p.val.2 then .inl p.val.1
    else .inr ⟨p.val,lt_of_le_of_ne p.property (Ne.symm h)⟩
  left_inv p := by
    cases p with
    | inl i => simp
    | inr p =>
      have h : p.val.1 ≠ p.val.2 := p.property.ne.symm
      simp [h]
  right_inv p := by
    dsimp only
    split_ifs with h
    · exact Subtype.ext (Prod.ext rfl h)
    · rfl

/-- Removing the outer diagonal removes precisely the incoming and
outgoing edges between that diagonal and its first lower diagonal. -/
theorem grskLowerEnergy_deleteOuterDiagonal {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) :
    grskLowerEnergy T =
      grskLowerEnergy (grskDeleteOuterDiagonal T) +
        ∑ i : Fin n, ((T (i.castSucc,i.castSucc)).val/(T (i.succ,i.castSucc)).val+
          (T (i.succ,i.castSucc)).val/(T (i.succ,i.succ)).val) := by
  let U := grskDeleteOuterDiagonal T
  have hPrev (i : Fin n) : previousIndex i.succ = i.castSucc := Fin.ext (by simp [previousIndex])
  have hPrev' (i : Fin n) (hi : i.val ≠ 0) : (previousIndex i).succ = i.castSucc := by
    apply Fin.ext
    simp only [Fin.val_succ,Fin.val_castSucc,previousIndex]
    omega
  let N (p : GRSKLowerIndex n) := (T (p.val.1.castSucc,p.val.2.castSucc)).val/(U p.val).val
  let W (p : GRSKLowerIndex n) := (U p.val).val/(T (p.val.1.succ,p.val.2.succ)).val
  have hN : (∑ p : GRSKStrictLowerIndex (n+1), (T (previousIndex p.val.1,p.val.2)).val/(T p.val).val) =
      (∑ p : GRSKLowerIndex n, N p) := by
    symm
    apply Fintype.sum_equiv (grskStrictLowerShiftEquiv n)
    intro p
    simp only [N,grskStrictLowerShiftEquiv,Equiv.coe_fn_mk,grskDeleteOuterDiagonal,U,hPrev]
  have hW : (∑ p : GRSKWestIndex (n+1), (T (p.val.1,previousIndex p.val.2)).val/(T p.val).val) =
      (∑ p : GRSKLowerIndex n, W p) := by
    symm
    apply Fintype.sum_equiv (grskWestShiftEquiv n)
    intro p
    simp only [W,grskWestShiftEquiv,Equiv.coe_fn_mk,grskDeleteOuterDiagonal,U,hPrev]
  have hSplit (F : GRSKLowerIndex n → ℝ) :
      (∑ p, F p) = (∑ i : Fin n, F ⟨(i,i),le_rfl⟩)+
        ∑ p : GRSKStrictLowerIndex n, F ⟨p.val,p.property.le⟩ := by
    rw [← Equiv.sum_comp (grskLowerSplitEquiv n) F,Fintype.sum_sum_type]
    rfl
  have hN' :
      (∑ p : GRSKStrictLowerIndex n, N ⟨p.val,p.property.le⟩) =
        ∑ p : GRSKStrictLowerIndex n, (U (previousIndex p.val.1,p.val.2)).val/(U p.val).val := by
    apply sum_congr rfl
    intro p _
    simp only [N,U,grskDeleteOuterDiagonal,hPrev' _ (show p.val.1.val ≠ 0 by have := p.property; omega)]
  have hW' :
      (∑ p : GRSKStrictLowerIndex n, W ⟨p.val,p.property.le⟩) =
        ∑ p : GRSKWestIndex n, (U (p.val.1,previousIndex p.val.2)).val/(U p.val).val := by
    apply Fintype.sum_equiv (grskStrictWestEquiv n)
    intro p
    have he : (⟨p.val.2.val+1,by have := p.property; omega⟩ : Fin n).castSucc = p.val.2.succ := Fin.ext rfl
    simp only [W,grskStrictWestEquiv,Equiv.coe_fn_mk,U,grskDeleteOuterDiagonal,he]
    have hp : previousIndex (⟨p.val.2.val+1,by have := p.property; omega⟩ : Fin n) = p.val.2 := by
      apply Fin.ext
      simp [previousIndex]
    rw [hp]
  rw [grskLowerEnergy_edge_sums T,grskLowerEnergy_edge_sums (grskDeleteOuterDiagonal T),hN,hW,
    hSplit N,hSplit W,hN',hW',Finset.sum_add_distrib]
  unfold N W U grskDeleteOuterDiagonal
  ring

private theorem grskDiagonalProduct_deleteOuterDiagonal {n : ℕ} (T : GRSKRectangle (n+2) (n+2))
    (j : Fin (n+1)) :
    grskDiagonalProduct T (Fin.last (n+1)) j.castSucc (j.val+1) =
      grskDiagonalProduct (grskDeleteOuterDiagonal T) (Fin.last n) j (j.val+1) := by
  unfold grskDiagonalProduct
  apply prod_congr rfl
  intro k hk
  have hj := j.isLt
  rw [mem_range] at hk
  unfold grskDeleteOuterDiagonal
  apply congrArg (fun p ↦ (T p).val)
  apply Prod.ext
  · apply Fin.ext
    simp only [grskDiagonalCell,Fin.val_succ,Fin.val_last]
    omega
  · apply Fin.ext
    simp only [grskDiagonalCell,Fin.val_castSucc]

theorem grskColumnType_deleteOuterDiagonal {n : ℕ} (T : GRSKRectangle (n+2) (n+2)) (j : Fin (n+1)) :
    grskColumnType T j.castSucc = grskColumnType (grskDeleteOuterDiagonal T) j := by
  have hmin₁ (i : Fin (n+1)) : min (n+1) i.val = i.val := min_eq_right (by omega)
  have hmin₂ (i : Fin (n+1)) : min n i.val = i.val := min_eq_right (by omega)
  have hp : previousIndex j.castSucc = (previousIndex j).castSucc := Fin.ext rfl
  unfold grskColumnType
  simp only [hmin₁,hmin₂,hp,Fin.val_castSucc,grskDiagonalProduct_deleteOuterDiagonal]

theorem grskColumnLogType_outerDiagonal {n : ℕ} (T : GRSKRectangle (n+2) (n+2)) :
    Real.log (grskColumnType T (Fin.last (n+1))) =
      (∑ i : Fin (n+2), Real.log (T (i,i)).val) -
        ∑ i : Fin (n+1), Real.log (T (i.succ,i.castSucc)).val := by
  have h := grskColumnLogType_eq_sum_diag T
  unfold grskColumnLogType at h
  rw [Fin.sum_univ_castSucc] at h
  have h₂ := grskColumnLogType_eq_sum_diag (grskDeleteOuterDiagonal T)
  unfold grskColumnLogType at h₂
  simp only [grskColumnType_deleteOuterDiagonal,grskDeleteOuterDiagonal] at h h₂
  linarith only [h,h₂]

/-- A lower pattern splits into its smaller pattern and one Givental
link between the reciprocals of its two outer diagonal rows. -/
theorem grskComplexSpectralPatternExponent_deleteOuterDiagonal {n : ℕ}
    (ν : Fin (n+2) → ℂ) (T : GRSKRectangle (n+2) (n+2)) :
    grskComplexSpectralPatternExponent ν T =
      grskComplexSpectralPatternExponent (fun i ↦ ν i.castSucc) (grskDeleteOuterDiagonal T) +
        (ν (Fin.last (n+1)) *
          (((∑ i : Fin (n+2), -Real.log (T (i,i)).val) -
            ∑ i : Fin (n+1), -Real.log (T (i.succ,i.castSucc)).val:ℝ):ℂ) -
            ((∑ i : Fin (n+1), ((T (i.castSucc,i.castSucc)).val/(T (i.succ,i.castSucc)).val+
              (T (i.succ,i.castSucc)).val/(T (i.succ,i.succ)).val):ℝ):ℂ)) := by
  simp only [grskComplexSpectralPatternExponent]
  rw [grskLowerEnergy_deleteOuterDiagonal T,Fin.sum_univ_castSucc
    (fun j ↦ ν j*(Real.log (grskColumnType T j):ℂ))]
  simp only [grskColumnType_deleteOuterDiagonal,grskColumnLogType_outerDiagonal,Complex.ofReal_add,
    Complex.ofReal_sub,Finset.sum_neg_distrib,Complex.ofReal_neg]
  ring

/-- Reinterpret the strict lower pattern as a smaller pattern with its
first diagonal separated from its interior. -/
@[expose] def grskPeelAnchorCoordinates (n : ℕ) :
    GRSKAnchorOff (n+1) ≃ᵐ GRSKAnchorPattern n :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (grskStrictLowerShiftEquiv n).symm).trans
    (grskSymmetricAnchorCoordinates n)

theorem measurePreserving_grskPeelAnchorCoordinates (n : ℕ) :
    MeasurePreserving (grskPeelAnchorCoordinates n) volume (volume.prod volume) :=
  (measurePreserving_grskSymmetricAnchorCoordinates n).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (grskStrictLowerShiftEquiv n).symm)

private theorem grskDeleteOuterDiagonal_expand_lower {n : ℕ} (d : GRSKAnchorDiag (n+1))
    (q : GRSKAnchorOff (n+1)) (p : Fin n × Fin n) (hp : p.2 ≤ p.1) :
    grskDeleteOuterDiagonal (grskExpandAnchorPattern (d,q)) p =
      grskExpandAnchorPattern (grskPeelAnchorCoordinates n q) p := by
  let e := grskStrictLowerShiftEquiv n
  let L := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm q
  have hL := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ ↦ ℝ) q (e ⟨p,hp⟩)
  have hAt : L ⟨p,hp⟩ = q (e ⟨p,hp⟩) := by
    simpa only [Equiv.symm_apply_apply] using hL
  apply Subtype.ext
  change (grskExpandAnchorPattern (d,q) (e ⟨p,hp⟩).val).val =
    (grskExpandAnchorPattern (grskPeelAnchorCoordinates n q) p).val
  rw [grskExpandAnchorPattern_strict]
  change Real.exp (q (e ⟨p,hp⟩)) = _
  rw [← hAt]
  rcases lt_or_eq_of_le hp with hlt | he
  · have hq := grskSymmetricAnchorCoordinates_lower L ⟨p,hlt⟩
    change (grskPeelAnchorCoordinates n q).2 ⟨p,hlt⟩ = _ at hq
    rw [grskExpandAnchorPattern_strict _ ⟨p,hlt⟩,hq]
  · obtain ⟨i,j⟩ := p
    change j = i at he
    subst j
    have hd := grskSymmetricAnchorCoordinates_diagonal L i
    change (grskPeelAnchorCoordinates n q).1 i = _ at hd
    rw [grskExpandAnchorPattern_diag,hd]

/-- The gRSK triangular weight factors into one Givental link and the
smaller triangular weight after peeling the outer diagonal. -/
theorem grskComplexSpectralAnchorWeight_peel {n : ℕ} (ν : Fin (n+2) → ℂ)
    (d : GRSKAnchorDiag (n+2)) (q : GRSKAnchorOff (n+2)) :
    grskComplexSpectralAnchorWeight ν (d,q) =
      whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates (fun i ↦ -d i))
        (whittakerLogCoordinates (fun i ↦ -(grskPeelAnchorCoordinates (n+1) q).1 i)) *
      grskComplexSpectralAnchorWeight (fun i ↦ ν i.castSucc) (grskPeelAnchorCoordinates (n+1) q) := by
  let T := grskExpandAnchorPattern (d,q)
  let t := grskPeelAnchorCoordinates (n+1) q
  have hSmall := grskComplexSpectralPatternExponent_congr (fun i ↦ ν i.castSucc)
    (fun p hp ↦ grskDeleteOuterDiagonal_expand_lower d q p hp)
  have hNext (i : Fin (n+1)) : (T (i.succ,i.castSucc)).val = Real.exp (t.1 i) := by
    change (grskDeleteOuterDiagonal T (i,i)).val = _
    rw [grskDeleteOuterDiagonal_expand_lower d q (i,i) le_rfl,grskExpandAnchorPattern_diag]
  have hD (i : Fin (n+2)) : (T (i,i)).val = Real.exp (d i) :=
    grskExpandAnchorPattern_diag (d,q) i
  change Complex.exp (grskComplexSpectralPatternExponent ν T) =
      whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates (fun i ↦ -d i))
        (whittakerLogCoordinates (fun i ↦ -t.1 i)) *
        Complex.exp (grskComplexSpectralPatternExponent (fun i ↦ ν i.castSucc) (grskExpandAnchorPattern t))
  rw [grskComplexSpectralPatternExponent_deleteOuterDiagonal,hSmall,Complex.exp_add,mul_comm]
  congr 1
  simp only [whittakerGiventalLink,whittakerLogCoordinates,hD,hNext,Real.log_exp,
    ← Real.exp_sub]
  simp_rw [show ∀ x y : ℝ, -x - -y = y-x by intros; ring]

/-- Givental rank recursion for the actual gRSK Whittaker integral,
when the triangular integrand is absolutely integrable. -/
theorem grskComplexWhittakerIntegral_rank_step {n : ℕ} (ν : Fin (n+2) → ℂ)
    (d : GRSKAnchorDiag (n+2))
    (hI : Integrable (fun q : GRSKAnchorOff (n+2) ↦ grskComplexSpectralAnchorWeight ν (d,q))) :
    grskComplexWhittakerIntegral ν d =
      ∫ e : GRSKAnchorDiag (n+1), whittakerGiventalLink (ν (Fin.last (n+1)))
        (whittakerLogCoordinates (fun i ↦ -d i)) (whittakerLogCoordinates (fun i ↦ -e i)) *
          grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) e := by
  let E := grskPeelAnchorCoordinates (n+1)
  let F (q : GRSKAnchorOff (n+2)) := grskComplexSpectralAnchorWeight ν (d,q)
  have hE := measurePreserving_grskPeelAnchorCoordinates (n+1)
  have hIC : Integrable (F ∘ E.symm) ((volume : Measure (GRSKAnchorDiag (n+1))).prod volume) :=
    (hE.symm E).integrable_comp_of_integrable hI
  unfold grskComplexWhittakerIntegral
  change (∫ q : GRSKAnchorOff (n+2), F q) = _
  rw [← (hE.symm E).integral_comp' F]
  change (∫ p : GRSKAnchorPattern (n+1), (F ∘ E.symm) p
    ∂(volume : Measure (GRSKAnchorDiag (n+1))).prod volume) = _
  rw [integral_prod _ hIC]
  apply integral_congr_ae
  refine ae_of_all _ fun e ↦ ?_
  change (∫ q : GRSKAnchorOff (n+1), F (E.symm (e,q))) =
    whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates (fun i ↦ -d i))
      (whittakerLogCoordinates (fun i ↦ -e i)) *
      (∫ q : GRSKAnchorOff (n+1), grskComplexSpectralAnchorWeight (fun i ↦ ν i.castSucc) (e,q))
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun q ↦ ?_
  change F (E.symm (e,q)) = _
  unfold F
  rw [grskComplexSpectralAnchorWeight_peel]
  change whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates (fun i ↦ -d i))
      (whittakerLogCoordinates (fun i ↦ -(E (E.symm (e,q))).1 i))*
      grskComplexSpectralAnchorWeight (fun i ↦ ν i.castSucc) (E (E.symm (e,q))) = _
  rw [MeasurableEquiv.apply_symm_apply]

end HalfSpaceKPZ.Polymer
