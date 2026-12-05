module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity

/-! # The diagonal and two strict triangular log coordinates -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

abbrev GRSKStrictLowerIndex (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

abbrev GRSKAnchorDiag (n : ℕ) := Fin n → ℝ

abbrev GRSKAnchorOff (n : ℕ) := GRSKStrictLowerIndex n → ℝ

abbrev GRSKAnchorPattern (n : ℕ) := GRSKAnchorDiag n × GRSKAnchorOff n

/-- Separate a weak triangular index into the diagonal and strict triangle. -/
def grskLowerIndexEquiv (n : ℕ) :
    Fin n ⊕ GRSKStrictLowerIndex n ≃ GRSKLowerIndex n where
  toFun
    | .inl i => ⟨(i,i), le_rfl⟩
    | .inr p => ⟨p.val, p.property.le⟩
  invFun p := if h : p.val.1 = p.val.2 then .inl p.val.1 else
    .inr ⟨p.val, lt_of_le_of_ne p.property (Ne.symm h)⟩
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

/-- Index a square by its diagonal and two strict triangles. -/
def grskFullIndexEquiv (n : ℕ) :
    (Fin n ⊕ GRSKStrictLowerIndex n) ⊕ GRSKStrictLowerIndex n ≃ (Fin n × Fin n) where
  toFun
    | .inl p => (grskLowerIndexEquiv n p).val
    | .inr p => p.val.swap
  invFun p := if h : p.2 ≤ p.1 then .inl ((grskLowerIndexEquiv n).symm ⟨p, h⟩) else
    .inr ⟨p.swap, lt_of_not_ge h⟩
  left_inv p := by
    cases p with
    | inl p =>
      dsimp only
      rw [dite_eq_left (grskLowerIndexEquiv n p).property, Equiv.symm_apply_apply]
    | inr p =>
      dsimp only
      have hp : ¬ p.val.swap.2 ≤ p.val.swap.1 := p.property.not_ge
      rw [dite_eq_right hp]
      congr 1
  right_inv p := by
    dsimp only
    split_ifs
    · exact congrArg Subtype.val ((grskLowerIndexEquiv n).apply_symm_apply _)
    · exact Prod.swap_swap p

/-- Read the diagonal and the two strict triangular patterns of a full
square. The upper triangle is indexed after transposition. -/
@[expose] noncomputable def grskFullAnchorCoordinates (n : ℕ) :
    ((Fin n × Fin n) → ℝ) ≃ᵐ GRSKAnchorPattern n × GRSKAnchorOff n :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (grskFullIndexEquiv n).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).prodCongr (MeasurableEquiv.refl _)))

/-- Read the diagonal and strict lower pattern in symmetric log coordinates. -/
@[expose] noncomputable def grskSymmetricAnchorCoordinates (n : ℕ) :
    (GRSKLowerIndex n → ℝ) ≃ᵐ GRSKAnchorPattern n :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (grskLowerIndexEquiv n).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))

theorem measurePreserving_grskFullAnchorCoordinates (n : ℕ) :
    MeasurePreserving (grskFullAnchorCoordinates n) volume ((volume.prod volume).prod volume) := by
  unfold grskFullAnchorCoordinates
  apply MeasurePreserving.comp
    (((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ GRSKStrictLowerIndex n ↦ ℝ)).prod
      (MeasurePreserving.id _)).comp
        (volume_measurePreserving_sumPiEquivProdPi (fun _ : (Fin n ⊕ GRSKStrictLowerIndex n) ⊕
          GRSKStrictLowerIndex n ↦ ℝ)))
    (volume_measurePreserving_piCongrLeft _ (grskFullIndexEquiv n).symm)

theorem measurePreserving_grskSymmetricAnchorCoordinates (n : ℕ) :
    MeasurePreserving (grskSymmetricAnchorCoordinates n) volume (volume.prod volume) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ GRSKStrictLowerIndex n ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft _ (grskLowerIndexEquiv n).symm)

theorem grskFullAnchorCoordinates_diagonal {n : ℕ} (x : (Fin n × Fin n) → ℝ) (i : Fin n) :
    (grskFullAnchorCoordinates n x).1.1 i = x (i,i) := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (grskFullIndexEquiv n).symm x
    (Sum.inl (Sum.inl i)) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply (grskFullIndexEquiv n).symm
    (β := fun _ ↦ ℝ) x (i,i)
  rw [show (grskFullIndexEquiv n).symm (i,i) = Sum.inl (Sum.inl i) from
    (grskFullIndexEquiv n).symm_apply_apply (Sum.inl (Sum.inl i))] at h
  exact h

theorem grskFullAnchorCoordinates_lower {n : ℕ} (x : (Fin n × Fin n) → ℝ) (p : GRSKStrictLowerIndex n) :
    (grskFullAnchorCoordinates n x).1.2 p = x p.val := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (grskFullIndexEquiv n).symm x
    (Sum.inl (Sum.inr p)) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply (grskFullIndexEquiv n).symm
    (β := fun _ ↦ ℝ) x p.val
  change _ = x p.val at h
  rw [show (grskFullIndexEquiv n).symm p.val = Sum.inl (Sum.inr p) from
    (grskFullIndexEquiv n).symm_apply_apply (Sum.inl (Sum.inr p))] at h
  exact h

theorem grskFullAnchorCoordinates_upper {n : ℕ} (x : (Fin n × Fin n) → ℝ) (p : GRSKStrictLowerIndex n) :
    (grskFullAnchorCoordinates n x).2 p = x p.val.swap := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (grskFullIndexEquiv n).symm x
    (Sum.inr p) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply (grskFullIndexEquiv n).symm
    (β := fun _ ↦ ℝ) x p.val.swap
  rw [show (grskFullIndexEquiv n).symm p.val.swap = Sum.inr p from
    (grskFullIndexEquiv n).symm_apply_apply (Sum.inr p)] at h
  exact h

theorem grskSymmetricAnchorCoordinates_diagonal {n : ℕ} (x : GRSKLowerIndex n → ℝ) (i : Fin n) :
    (grskSymmetricAnchorCoordinates n x).1 i = x ⟨(i,i), le_rfl⟩ := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (grskLowerIndexEquiv n).symm x (Sum.inl i) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply (grskLowerIndexEquiv n).symm
    (β := fun _ ↦ ℝ) x ⟨(i,i), le_rfl⟩
  rw [show (grskLowerIndexEquiv n).symm ⟨(i,i),le_rfl⟩ = Sum.inl i from
    (grskLowerIndexEquiv n).symm_apply_apply (Sum.inl i)] at h
  exact h

theorem grskSymmetricAnchorCoordinates_lower {n : ℕ} (x : GRSKLowerIndex n → ℝ) (p : GRSKStrictLowerIndex n) :
    (grskSymmetricAnchorCoordinates n x).2 p = x ⟨p.val, p.property.le⟩ := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (grskLowerIndexEquiv n).symm x (Sum.inr p) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply (grskLowerIndexEquiv n).symm
    (β := fun _ ↦ ℝ) x ⟨p.val, p.property.le⟩
  rw [show (grskLowerIndexEquiv n).symm ⟨p.val,p.property.le⟩ = Sum.inr p from
    (grskLowerIndexEquiv n).symm_apply_apply (Sum.inr p)] at h
  exact h

end HalfSpaceKPZ.Polymer
