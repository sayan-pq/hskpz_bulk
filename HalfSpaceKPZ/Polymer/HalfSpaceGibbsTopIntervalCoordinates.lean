module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopInterval

/-! # Exterior and interior coordinates of a finite resampling interval -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- The exterior keeps the lower curves and all top sites at or beyond
the two boundary offsets. -/
@[expose] def HalfSpaceTopIntervalExterior (T a m : ℕ) (q : GRSKTrapezoidLowerIndex (T:ℤ) 0) : Prop :=
  let z := (halfSpaceZigzagEquiv T).symm q
  0 < z.val.2 ∨ z.val.1 ≤ a ∨ a+m+1 ≤ z.val.1

instance halfSpaceTopIntervalExterior_decidable (T a m : ℕ) : DecidablePred (HalfSpaceTopIntervalExterior T a m) := by
  intro q
  unfold HalfSpaceTopIntervalExterior
  infer_instance

theorem halfSpaceTopIntervalExterior_iff {T a m : ℕ} (z : HalfSpaceZigzagIndex T) :
    HalfSpaceTopIntervalExterior T a m (halfSpaceZigzagEquiv T z) ↔
      0 < z.val.2 ∨ z.val.1 ≤ a ∨ a+m+1 ≤ z.val.1 := by
  simp only [HalfSpaceTopIntervalExterior,Equiv.symm_apply_apply]

@[expose] def halfSpaceTopIntervalIndex {T a m : ℕ} (hT : a+m+1 ≤ 2*T) (j : Fin m) : HalfSpaceZigzagIndex T :=
  ⟨(a+j.val+1,0),by have := j.isLt; dsimp; omega⟩

theorem halfSpaceTopIntervalIndex_mem {T a m : ℕ} (hT : a+m+1 ≤ 2*T) (j : Fin m) :
    ¬ HalfSpaceTopIntervalExterior T a m (halfSpaceZigzagEquiv T (halfSpaceTopIntervalIndex hT j)) := by
  rw [halfSpaceTopIntervalExterior_iff]
  have := j.isLt
  dsimp only [halfSpaceTopIntervalIndex]
  omega

/-- Consecutive numerical offsets give the exact interior array indices. -/
@[expose] def halfSpaceTopIntervalIndexEquiv {T a m : ℕ} (hT : a+m+1 ≤ 2*T) :
    Fin m ≃ {q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // ¬ HalfSpaceTopIntervalExterior T a m q} where
  toFun j := ⟨halfSpaceZigzagEquiv T (halfSpaceTopIntervalIndex hT j),halfSpaceTopIntervalIndex_mem hT j⟩
  invFun q := ⟨((halfSpaceZigzagEquiv T).symm q.val).val.1-a-1,by
    have h := q.property
    unfold HalfSpaceTopIntervalExterior at h
    dsimp only at h
    omega⟩
  left_inv j := by
    apply Fin.ext
    change ((halfSpaceZigzagEquiv T).symm (halfSpaceZigzagEquiv T (halfSpaceTopIntervalIndex hT j))).val.1-a-1 = j.val
    rw [Equiv.symm_apply_apply]
    dsimp only [halfSpaceTopIntervalIndex]
    omega
  right_inv q := by
    apply Subtype.ext
    let z := (halfSpaceZigzagEquiv T).symm q.val
    change halfSpaceZigzagEquiv T (halfSpaceTopIntervalIndex hT ⟨z.val.1-a-1,_⟩) = q.val
    rw [← (halfSpaceZigzagEquiv T).apply_symm_apply q.val]
    apply congrArg (halfSpaceZigzagEquiv T)
    apply Subtype.ext
    have h := q.property
    change ¬ (0 < z.val.2 ∨ z.val.1 ≤ a ∨ a+m+1 ≤ z.val.1) at h
    apply Prod.ext
    · change a+(z.val.1-a-1)+1 = z.val.1
      omega
    · change 0 = z.val.2
      omega

/-- In the conditional density, reindexing the interior as consecutive
heights is a measure-preserving product-coordinate permutation. -/
@[expose] def halfSpaceTopIntervalCoordinates {T a m : ℕ} (hT : a+m+1 ≤ 2*T) :
    ({q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // ¬ HalfSpaceTopIntervalExterior T a m q} → ℝ) ≃ᵐ (Fin m → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) (halfSpaceTopIntervalIndexEquiv hT).symm

theorem measurePreserving_halfSpaceTopIntervalCoordinates {T a m : ℕ} (hT : a+m+1 ≤ 2*T) :
    MeasurePreserving (halfSpaceTopIntervalCoordinates hT) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) (halfSpaceTopIntervalIndexEquiv hT).symm

abbrev halfSpaceTopIntervalSplit (T a m : ℕ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : GRSKTrapezoidLowerIndex (T:ℤ) 0 ↦ ℝ)
    (HalfSpaceTopIntervalExterior T a m)

theorem halfSpaceTopIntervalPath_split {T a m : ℕ} (hT : a+m+1 ≤ 2*T)
    (z : ({q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // HalfSpaceTopIntervalExterior T a m q} → ℝ) ×
      ({q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // ¬ HalfSpaceTopIntervalExterior T a m q} → ℝ)) :
    halfSpaceTopIntervalPath T a m ((halfSpaceTopIntervalSplit T a m).symm z) = halfSpaceTopIntervalCoordinates hT z.2 := by
  funext j
  let q := halfSpaceZigzagEquiv T (halfSpaceTopIntervalIndex hT j)
  have hI : a+j.val+1+2*0 ≤ 2*T := (halfSpaceTopIntervalIndex hT j).property
  have hP : ¬ HalfSpaceTopIntervalExterior T a m q := halfSpaceTopIntervalIndex_mem hT j
  change triangularLogLineValue T ((halfSpaceTopIntervalSplit T a m).symm z) (a+j.val+1) 0 = _
  rw [triangularLogLineValue,dite_eq_left hI]
  change (Equiv.piEquivPiSubtypeProd (HalfSpaceTopIntervalExterior T a m) (fun _ ↦ ℝ)).symm z q = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_right hP]
  unfold halfSpaceTopIntervalCoordinates
  have hIdx : (⟨q,hP⟩ : {q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // ¬ HalfSpaceTopIntervalExterior T a m q}) =
      halfSpaceTopIntervalIndexEquiv hT j := Subtype.ext rfl
  rw [hIdx]
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m ↦ ℝ)
    (halfSpaceTopIntervalIndexEquiv hT).symm z.2 (halfSpaceTopIntervalIndexEquiv hT j)
  simpa only [Equiv.symm_apply_apply] using h.symm

end HalfSpaceKPZ.Polymer
