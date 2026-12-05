module

public import HalfSpaceKPZ.Polymer.WhittakerComplexBumpStade

/-! # Reflection and inversion of the triangular Whittaker pattern -/

public section

open Finset MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- Reflect the square in the opposite diagonal and reciprocate each entry.
This reflection preserves the lower triangle. -/
@[expose] noncomputable def grskAntiDiagonalInverse {n : ℕ} (T : GRSKRectangle n n) : GRSKRectangle n n :=
  fun p ↦ ⟨(T (p.2.rev,p.1.rev)).val⁻¹, inv_pos.mpr (T _).property⟩

private abbrev NorthEdge (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}
private abbrev WestEdge (n : ℕ) := {p : Fin n × Fin n // p.2 ≤ p.1 ∧ p.2.val ≠ 0}

private theorem previousIndex_rev_previousIndex {n : ℕ} (i : Fin n) (hi : i.val ≠ 0) :
    previousIndex ((previousIndex i).rev) = i.rev := by
  apply Fin.ext
  simp only [previousIndex,Fin.val_rev]
  have := i.isLt
  omega

private theorem rev_previousIndex_ne_zero {n : ℕ} (i : Fin n) (hi : i.val ≠ 0) :
    (previousIndex i).rev.val ≠ 0 := by
  simp only [previousIndex,Fin.val_rev]
  have := i.isLt
  omega

private def northToWestEdge (n : ℕ) : NorthEdge n ≃ WestEdge n where
  toFun p := ⟨(p.val.2.rev,(previousIndex p.val.1).rev),
    Fin.rev_le_rev.mpr (show p.val.2 ≤ previousIndex p.val.1 by
      have h := p.property
      change p.val.2.val < p.val.1.val at h
      change p.val.2.val ≤ p.val.1.val-1
      omega),rev_previousIndex_ne_zero _ (by have := p.property; omega)⟩
  invFun p := ⟨((previousIndex p.val.2).rev,p.val.1.rev),Fin.rev_lt_rev.mpr (by
    have h := p.property
    change p.val.2.val-1 < p.val.1.val
    omega)⟩
  left_inv p := by
    apply Subtype.ext
    simp only [previousIndex_rev_previousIndex _ (show p.val.1.val ≠ 0 by have := p.property; omega),Fin.rev_rev]
  right_inv p := by
    apply Subtype.ext
    simp only [previousIndex_rev_previousIndex _ p.property.2,Fin.rev_rev]

private theorem grskLowerEnergy_eq_edgeSums {n : ℕ} (T : GRSKRectangle n n) :
    grskLowerEnergy T =
      (∑ p : NorthEdge n, (T (previousIndex p.val.1,p.val.2)).val/(T p.val).val) +
      (∑ p : WestEdge n, (T (p.val.1,previousIndex p.val.2)).val/(T p.val).val) := by
  unfold grskLowerEnergy grskLowerIncoming
  simp_rw [add_div,ite_div,zero_div,Finset.sum_add_distrib,← Finset.sum_filter]
  simp_rw [← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

/-- The reflected inverse preserves the soft interaction energy. Each
north edge is paired with the corresponding west edge. -/
theorem grskLowerEnergy_antiDiagonalInverse {n : ℕ} (T : GRSKRectangle n n) :
    grskLowerEnergy (grskAntiDiagonalInverse T) = grskLowerEnergy T := by
  rw [grskLowerEnergy_eq_edgeSums,grskLowerEnergy_eq_edgeSums]
  have hN (U : GRSKRectangle n n) :
      (∑ p : NorthEdge n, (grskAntiDiagonalInverse U (previousIndex p.val.1,p.val.2)).val/
          (grskAntiDiagonalInverse U p.val).val) =
        ∑ q : WestEdge n, (U (q.val.1,previousIndex q.val.2)).val/(U q.val).val := by
    apply Fintype.sum_equiv (northToWestEdge n)
    intro p
    have hp : p.val.1.val ≠ 0 := by have := p.property; omega
    simp only [grskAntiDiagonalInverse,northToWestEdge,Equiv.coe_fn_mk,previousIndex_rev_previousIndex _ hp]
    rw [inv_div_inv]
  have hInv : grskAntiDiagonalInverse (grskAntiDiagonalInverse T) = T := by
    funext p
    apply Subtype.ext
    simp only [grskAntiDiagonalInverse,Fin.rev_rev,inv_inv]
  have hW := hN (grskAntiDiagonalInverse T)
  rw [hInv] at hW
  rw [hN,hW.symm,add_comm]

private theorem antiDiagonal_grskDiagonalCell {n : ℕ} (j : Fin (n+1)) (k : Fin (j.val+1)) :
    let p := grskDiagonalCell (Fin.last n) j k.val
    (p.2.rev,p.1.rev) = grskDiagonalCell (Fin.last n) j k.rev.val := by
  intro p
  apply Prod.ext <;> apply Fin.ext
  · simp only [p,grskDiagonalCell,Fin.val_rev,Fin.val_last]
    have hj := j.isLt
    have hk := k.isLt
    omega
  · simp only [p,grskDiagonalCell,Fin.val_rev,Fin.val_last]
    have hj := j.isLt
    have hk := k.isLt
    omega

private theorem grskDiagonalProduct_antiDiagonalInverse {n : ℕ} (T : GRSKRectangle (n+1) (n+1))
    (j : Fin (n+1)) :
    grskDiagonalProduct (grskAntiDiagonalInverse T) (Fin.last n) j (j.val+1) =
      (grskDiagonalProduct T (Fin.last n) j (j.val+1))⁻¹ := by
  unfold grskDiagonalProduct
  rw [← prod_inv_distrib,← Fin.prod_univ_eq_prod_range _ (j.val+1),← Fin.prod_univ_eq_prod_range _ (j.val+1)]
  apply Fintype.prod_equiv Fin.revPerm
  intro k
  let p := grskDiagonalCell (Fin.last n) j k.val
  change (T (p.2.rev,p.1.rev)).val⁻¹ = (T (grskDiagonalCell (Fin.last n) j k.rev.val)).val⁻¹
  rw [antiDiagonal_grskDiagonalCell j k]

/-- Reflection and inversion reciprocate every column-type coordinate. -/
theorem grskColumnType_antiDiagonalInverse {n : ℕ} (T : GRSKRectangle (n+1) (n+1)) (j : Fin (n+1)) :
    grskColumnType (grskAntiDiagonalInverse T) j = (grskColumnType T j)⁻¹ := by
  have hmin (i : Fin (n+1)) : min n i.val = i.val := min_eq_right (Nat.le_of_lt_succ i.isLt)
  unfold grskColumnType
  simp only [hmin,grskDiagonalProduct_antiDiagonalInverse]
  split_ifs <;> simp [div_eq_mul_inv,mul_comm]

/-- A reciprocal diagram reflection changes the sign of each spectral
parameter and fixes the interaction term in the exponent. -/
theorem grskComplexSpectralPatternExponent_antiDiagonalInverse {n : ℕ}
    (β : Fin (n+1) → ℂ) (T : GRSKRectangle (n+1) (n+1)) :
    grskComplexSpectralPatternExponent β (grskAntiDiagonalInverse T) =
      grskComplexSpectralPatternExponent (fun j ↦ -β j) T := by
  simp only [grskComplexSpectralPatternExponent,grskLowerEnergy_antiDiagonalInverse,
    grskColumnType_antiDiagonalInverse,Real.log_inv,Complex.ofReal_neg,mul_neg,neg_mul]

private def grskStrictAntiDiagonalPerm (n : ℕ) : Equiv.Perm (GRSKStrictLowerIndex n) :=
  let f (p : GRSKStrictLowerIndex n) : GRSKStrictLowerIndex n :=
    ⟨(p.val.2.rev,p.val.1.rev),Fin.rev_lt_rev.mpr p.property⟩
  ⟨f,f,fun p ↦ Subtype.ext (by simp [f]),fun p ↦ Subtype.ext (by simp [f])⟩

private noncomputable def grskNegReindex {I : Type*} (e : Equiv.Perm I) : (I → ℝ) ≃ᵐ (I → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e.symm).trans (MeasurableEquiv.neg (I → ℝ))

private theorem grskNegReindex_apply {I : Type*} (e : Equiv.Perm I) (x : I → ℝ) (i : I) :
    grskNegReindex e x i = -(x (e i)) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ ↦ ℝ) x (e i)
  change -((MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) e.symm) x i) = -(x (e i))
  rw [← h,Equiv.symm_apply_apply]

private theorem measurePreserving_grskNegReindex {I : Type*} [Fintype I] (e : Equiv.Perm I) :
    MeasurePreserving (grskNegReindex e) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure (I → ℝ))).comp
    (volume_measurePreserving_piCongrLeft (fun _ : I ↦ ℝ) e.symm)

/-- Reflect and negate the logarithms on the shared diagonal. -/
@[expose] noncomputable def grskReflectedLogDiagonal {n : ℕ} (d : GRSKAnchorDiag n) : GRSKAnchorDiag n :=
  fun i ↦ -d i.rev

private theorem grskExpandAnchorPattern_reflect {n : ℕ} (d : GRSKAnchorDiag n) (q : GRSKAnchorOff n)
    (p : Fin n × Fin n) (hp : p.2 ≤ p.1) :
    grskExpandAnchorPattern (grskReflectedLogDiagonal d,grskNegReindex (grskStrictAntiDiagonalPerm n) q) p =
      grskAntiDiagonalInverse (grskExpandAnchorPattern (d,q)) p := by
  apply Subtype.ext
  rcases lt_or_eq_of_le hp with h | h
  · let p' : GRSKStrictLowerIndex n := ⟨p,h⟩
    let q' := grskStrictAntiDiagonalPerm n p'
    change (grskExpandAnchorPattern (grskReflectedLogDiagonal d,grskNegReindex (grskStrictAntiDiagonalPerm n) q) p'.val).val =
      ((grskExpandAnchorPattern (d,q) q'.val).val)⁻¹
    rw [grskExpandAnchorPattern_strict,grskExpandAnchorPattern_strict]
    change Real.exp (grskNegReindex (grskStrictAntiDiagonalPerm n) q p') = (Real.exp (q q'))⁻¹
    rw [grskNegReindex_apply,Real.exp_neg]
  · obtain ⟨i,j⟩ := p
    change j = i at h
    subst j
    change (grskExpandAnchorPattern (grskReflectedLogDiagonal d,grskNegReindex (grskStrictAntiDiagonalPerm n) q) (i,i)).val =
      ((grskExpandAnchorPattern (d,q) (i.rev,i.rev)).val)⁻¹
    rw [grskExpandAnchorPattern_diag,grskExpandAnchorPattern_diag]
    change Real.exp (-d i.rev) = (Real.exp (d i.rev))⁻¹
    rw [Real.exp_neg]

/-- The complex Whittaker integral at the negative reversed diagonal has
the opposite spectral parameters. -/
theorem grskComplexWhittakerIntegral_reflect {n : ℕ} (β : Fin (n+1) → ℂ) (d : GRSKAnchorDiag (n+1)) :
    grskComplexWhittakerIntegral β (grskReflectedLogDiagonal d) =
      grskComplexWhittakerIntegral (fun j ↦ -β j) d := by
  let e := grskNegReindex (grskStrictAntiDiagonalPerm (n+1))
  let F (q : GRSKAnchorOff (n+1)) := grskComplexSpectralAnchorWeight β (grskReflectedLogDiagonal d,q)
  have hE : MeasurePreserving e volume volume := measurePreserving_grskNegReindex _
  change (∫ q, F q) = _
  rw [← hE.integral_comp' F]
  apply integral_congr_ae
  exact ae_of_all _ fun q ↦ by
    unfold F grskComplexSpectralAnchorWeight
    change Complex.exp (grskComplexSpectralPatternExponent β (grskExpandAnchorPattern
      (grskReflectedLogDiagonal d,grskNegReindex (grskStrictAntiDiagonalPerm (n+1)) q))) = _
    rw [grskComplexSpectralPatternExponent_congr β (grskExpandAnchorPattern_reflect d q),
      grskComplexSpectralPatternExponent_antiDiagonalInverse]

/-- The Laplace factor at the southeast corner, with spectral signs
reversed from the northwest form of Bump–Stade. -/
theorem integral_grskComplexWhittaker_mul_southeast {n : ℕ} (α β : Fin (n+1) → ℂ)
    (h : ∀ i j, 0 < (α i+β j).re) :
    (∫ d : GRSKAnchorDiag (n+1), (Real.exp (-Real.exp (d (Fin.last n))):ℂ)*
      grskComplexWhittakerIntegral (fun j ↦ -β j) d*grskComplexWhittakerIntegral (fun j ↦ -α j) d) =
      ∏ p : Fin (n+1) × Fin (n+1), Complex.Gamma (α p.1+β p.2) := by
  let F (d : GRSKAnchorDiag (n+1)) := (Real.exp (-Real.exp (d (Fin.last n))):ℂ)*
    grskComplexWhittakerIntegral (fun j ↦ -β j) d*grskComplexWhittakerIntegral (fun j ↦ -α j) d
  let e := grskNegReindex (Fin.revPerm : Equiv.Perm (Fin (n+1)))
  have he : MeasurePreserving e volume volume := measurePreserving_grskNegReindex _
  change (∫ d, F d) = _
  rw [← he.integral_comp' F]
  refine (integral_congr_ae (ae_of_all _ fun d ↦ ?_)).trans
    (integral_grskComplexWhittaker_mul_grskComplexWhittaker α β h)
  have hd' : e d = grskReflectedLogDiagonal d := funext (grskNegReindex_apply _ d)
  rw [hd']
  unfold F
  rw [grskComplexWhittakerIntegral_reflect,grskComplexWhittakerIntegral_reflect]
  simp only [neg_neg]
  have hd : grskReflectedLogDiagonal d (Fin.last n) = -d 0 := by
    simp [grskReflectedLogDiagonal]
  rw [hd,show Real.exp (-d 0) = (Real.exp (d 0))⁻¹ from Real.exp_neg _,neg_div,one_div]

end HalfSpaceKPZ.Polymer
