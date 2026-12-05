module

public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorCoordinates

/-! # The two patterns of a rectangular geometric RSK output -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

abbrev TowerRectangleIndex (m n : ℕ) := Fin (m+1) × Fin (n+1)

abbrev TowerRectangleDiagonal (m n : ℕ) :=
  {p : TowerRectangleIndex m n // n+p.1.val = m+p.2.val}

abbrev TowerRectangleLower (m n : ℕ) :=
  {p : TowerRectangleIndex m n // m+p.2.val < n+p.1.val}

abbrev TowerRectangleUpper (m n : ℕ) :=
  {p : TowerRectangleIndex m n // n+p.1.val < m+p.2.val}

abbrev TowerRectanglePatterns (m n : ℕ) := (TowerRectangleDiagonal m n → ℝ) ×
  ((TowerRectangleLower m n → ℝ) × (TowerRectangleUpper m n → ℝ))

/-- A rectangular output splits along the northwest diagonal from its
southeast corner. The two strict sides need not have the same dimension. -/
@[expose] def towerRectangleIndexEquiv (m n : ℕ) :
    TowerRectangleDiagonal m n ⊕ (TowerRectangleLower m n ⊕ TowerRectangleUpper m n) ≃
      TowerRectangleIndex m n where
  toFun
    | .inl p => p.val
    | .inr (.inl p) => p.val
    | .inr (.inr p) => p.val
  invFun p := if h : n+p.1.val = m+p.2.val then .inl ⟨p,h⟩ else
    if h' : m+p.2.val < n+p.1.val then .inr (.inl ⟨p,h'⟩) else
      .inr (.inr ⟨p,by omega⟩)
  left_inv := by
    rintro (p | (p | p))
    · simp [p.property]
    · have h := p.property
      have h' : n+p.val.1.val ≠ m+p.val.2.val := by omega
      simp [h,h']
    · have h := p.property
      have h' : n+p.val.1.val ≠ m+p.val.2.val := by omega
      have h'' : ¬m+p.val.2.val < n+p.val.1.val := by omega
      simp [h',h'']
  right_inv := by
    intro p
    dsimp only
    split_ifs <;> rfl

/-- The split into shape and the two patterns is a reindexing of the
independent rectangular log coordinates. -/
@[expose] noncomputable def towerRectangleCoordinates (m n : ℕ) :
    (TowerRectangleIndex m n → ℝ) ≃ᵐ TowerRectanglePatterns m n :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (towerRectangleIndexEquiv m n).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))))

theorem measurePreserving_towerRectangleCoordinates (m n : ℕ) :
    MeasurePreserving (towerRectangleCoordinates m n) volume (volume.prod (volume.prod volume)) := by
  unfold towerRectangleCoordinates
  apply MeasurePreserving.comp
    (((MeasurePreserving.id _).prod
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : TowerRectangleLower m n ⊕
        TowerRectangleUpper m n ↦ ℝ))).comp
        (volume_measurePreserving_sumPiEquivProdPi (fun _ : TowerRectangleDiagonal m n ⊕
          (TowerRectangleLower m n ⊕ TowerRectangleUpper m n) ↦ ℝ)))
    (volume_measurePreserving_piCongrLeft _ (towerRectangleIndexEquiv m n).symm)

theorem towerRectangleCoordinates_diagonal {m n : ℕ} (x : TowerRectangleIndex m n → ℝ)
    (p : TowerRectangleDiagonal m n) : (towerRectangleCoordinates m n x).1 p = x p.val := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (towerRectangleIndexEquiv m n).symm x (Sum.inl p) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply (towerRectangleIndexEquiv m n).symm
    (β := fun _ ↦ ℝ) x p.val
  rw [show (towerRectangleIndexEquiv m n).symm p.val = Sum.inl p from
    (towerRectangleIndexEquiv m n).symm_apply_apply (Sum.inl p)] at h
  exact h

theorem towerRectangleCoordinates_lower {m n : ℕ} (x : TowerRectangleIndex m n → ℝ)
    (p : TowerRectangleLower m n) : (towerRectangleCoordinates m n x).2.1 p = x p.val := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (towerRectangleIndexEquiv m n).symm x (Sum.inr (Sum.inl p)) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply (towerRectangleIndexEquiv m n).symm
    (β := fun _ ↦ ℝ) x p.val
  rw [show (towerRectangleIndexEquiv m n).symm p.val = Sum.inr (Sum.inl p) from
    (towerRectangleIndexEquiv m n).symm_apply_apply (Sum.inr (Sum.inl p))] at h
  exact h

theorem towerRectangleCoordinates_upper {m n : ℕ} (x : TowerRectangleIndex m n → ℝ)
    (p : TowerRectangleUpper m n) : (towerRectangleCoordinates m n x).2.2 p = x p.val := by
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (towerRectangleIndexEquiv m n).symm x (Sum.inr (Sum.inr p)) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply (towerRectangleIndexEquiv m n).symm
    (β := fun _ ↦ ℝ) x p.val
  rw [show (towerRectangleIndexEquiv m n).symm p.val = Sum.inr (Sum.inr p) from
    (towerRectangleIndexEquiv m n).symm_apply_apply (Sum.inr (Sum.inr p))] at h
  exact h

end HalfSpaceKPZ.Polymer
