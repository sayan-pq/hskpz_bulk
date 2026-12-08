import SixVertexJams.BridgeNonintersection
import SixVertexJams.BrownianBlockLimits

/-!
# Free Brownian bridges in descending rank order
-/

namespace SixVertexJams.LineEnsemble

open MeasureTheory Set Filter Brownian Dyson
open scoped Topology ENNReal NNReal

noncomputable section

def reverseBlock {m : ℕ} (Z : Block m) : Block m := fun j => Z j.rev

theorem continuous_reverseBlock (m : ℕ) : Continuous (@reverseBlock m) :=
  continuous_pi fun j => continuous_apply j.rev

theorem reverseBlock_reverseBlock {m : ℕ} (Z : Block m) : reverseBlock (reverseBlock Z) = Z := by
  ext i t
  simp [reverseBlock]

def freeBlockOrdered (m : ℕ) : Set (Block m) :=
  reverseBlock ⁻¹' strictlyOrderedBridges (m + 1)

theorem mem_freeBlockOrdered {m : ℕ} {Z : Block m} :
    Z ∈ freeBlockOrdered m ↔ ∀ (j : Fin m) (t : UnitTime), Z j.succ t < Z j.castSucc t := by
  have hRev : StrictAnti (Fin.rev : Fin (m + 1) → Fin (m + 1)) :=
    fun _ _ h => Fin.rev_lt_rev.mpr h
  constructor
  · intro h j t
    have hh : StrictMono (fun i : Fin (m + 1) => Z i.rev t) := h t
    have hs := hh (hRev (Fin.castSucc_lt_succ (i := j)))
    simpa only [Fin.rev_rev] using hs
  · intro h t
    have hs : StrictAnti (fun i : Fin (m + 1) => Z i t) :=
      Fin.strictAnti_iff_succ_lt.mpr fun j => h j t
    exact fun _ _ hij => hs (hRev hij)

theorem isOpen_freeBlockOrdered (m : ℕ) : IsOpen (freeBlockOrdered m) :=
  (isOpen_strictlyOrderedBridges _).preimage (continuous_reverseBlock m)

def freeBlockCrossing (m : ℕ) : Set (Block m) :=
  {Z | ∃ (j : Fin m) (t : UnitTime), Z j.castSucc t < Z j.succ t}

theorem isOpen_freeBlockCrossing (m : ℕ) : IsOpen (freeBlockCrossing m) := by
  have h : freeBlockCrossing m =
      ⋃ (j : Fin m) (t : UnitTime), {Z : Block m | Z j.castSucc t < Z j.succ t} := by
    ext Z
    simp only [freeBlockCrossing, mem_setOf_eq, mem_iUnion]
  rw [h]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt (by fun_prop) (by fun_prop)

theorem disjoint_freeBlockOrdered_crossing (m : ℕ) :
    Disjoint (freeBlockOrdered m) (freeBlockCrossing m) := by
  rw [Set.disjoint_left]
  intro Z hZ hC
  obtain ⟨j, t, h⟩ := hC
  exact (not_lt_of_ge (mem_freeBlockOrdered.mp hZ j t).le) h

theorem independentUnitBridges_reverse {m : ℕ} (x y : Fin (m + 1) → ℝ) :
    (independentUnitBridges (x ∘ Fin.rev) (y ∘ Fin.rev)).map reverseBlock =
      independentUnitBridges x y := by
  unfold independentUnitBridges
  have he : (↑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => UnitPath) Fin.revPerm) :
      Block m → Block m) = reverseBlock := by
    funext Z i
    simpa only [Fin.revPerm_apply, Fin.rev_rev, reverseBlock] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => UnitPath) Fin.revPerm Z i.rev)
  rw [← he]
  exact Measure.pi_map_piCongrLeft Fin.revPerm (fun i => brownianUnitBridgeFromTo (x i) (y i))

theorem ae_freeBlockOrdered_or_crossing {m : ℕ} {x y : Fin (m + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    ∀ᵐ Z ∂independentUnitBridges x y, Z ∈ freeBlockOrdered m ∪ freeBlockCrossing m := by
  have hRev : StrictAnti (Fin.rev : Fin (m + 1) → Fin (m + 1)) :=
    fun _ _ h => Fin.rev_lt_rev.mpr h
  rw [← independentUnitBridges_reverse x y]
  apply (ae_map_iff (p := (· ∈ freeBlockOrdered m ∪ freeBlockCrossing m))
    (continuous_reverseBlock m).measurable.aemeasurable
    ((isOpen_freeBlockOrdered m).union (isOpen_freeBlockCrossing m)).measurableSet).mpr
  filter_upwards [ae_strictlyOrderedBridges_or_crossing
    (x := x ∘ Fin.rev) (y := y ∘ Fin.rev) (fun _ _ h => hx (hRev h))
    (fun _ _ h => hy (hRev h))] with Z hZ
  rcases hZ with hz | ⟨i, j, t, hij, ht⟩
  · exact Or.inl (by simpa [freeBlockOrdered, reverseBlock_reverseBlock] using hz)
  · refine Or.inr ?_
    by_contra! hc
    have ho : Antitone (fun k : Fin (m + 1) => reverseBlock Z k t) :=
      Fin.antitone_iff_succ_le.mpr fun k => le_of_not_gt (fun hh => hc ⟨k, t, hh⟩)
    have h := ho (hRev hij).le
    simp only [reverseBlock, Fin.rev_rev] at h
    exact (not_lt_of_ge h) ht

theorem independentUnitBridges_freeBlockOrdered_pos {m : ℕ} {x y : Fin (m + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    0 < independentUnitBridges x y (freeBlockOrdered m) := by
  have hRev : StrictAnti (Fin.rev : Fin (m + 1) → Fin (m + 1)) :=
    fun _ _ h => Fin.rev_lt_rev.mpr h
  rw [← independentUnitBridges_reverse x y, Measure.map_apply (continuous_reverseBlock m).measurable
    (isOpen_freeBlockOrdered m).measurableSet]
  have hs : reverseBlock ⁻¹' freeBlockOrdered m = strictlyOrderedBridges (m + 1) := by
    ext Z
    simp only [freeBlockOrdered, mem_preimage, reverseBlock_reverseBlock]
  rw [hs]
  exact independentUnitBridges_nonintersection_pos
    (fun _ _ h => hx (hRev h)) (fun _ _ h => hy (hRev h))

/-- The normalized restriction of the independent bridges to strict order,
using the rightmost-first coordinates of the six-vertex model. -/
def freeBrownianBlockLaw {m : ℕ} (x y : Fin (m + 1) → ℝ)
    (_hx : StrictAnti x) (_hy : StrictAnti y) : ProbabilityMeasure (Block m) :=
  FiniteMeasure.normalize ⟨(independentUnitBridges x y).restrict (freeBlockOrdered m), inferInstance⟩

theorem freeBrownianBlockLaw_eq_reverse {m : ℕ} {x y : Fin (m + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    (freeBrownianBlockLaw x y hx hy : Measure (Block m)) =
      (nonintersectingUnitBridgeMeasure (x ∘ Fin.rev) (y ∘ Fin.rev)).map reverseBlock := by
  let μ := independentUnitBridges x y
  let ρ : FiniteMeasure (Block m) := ⟨μ.restrict (freeBlockOrdered m), inferInstance⟩
  have hPos := independentUnitBridges_freeBlockOrdered_pos hx hy
  have hρ0 : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun w : FiniteMeasure (Block m) => (w : Measure (Block m)) univ) h
    change μ.restrict (freeBlockOrdered m) univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact hPos.ne' he
  change (ρ.normalize : Measure (Block m)) = _
  rw [ρ.toMeasure_normalize_eq_of_nonzero hρ0]
  have hMass : (ρ.mass⁻¹ : ℝ≥0) = ((μ (freeBlockOrdered m)).toNNReal)⁻¹ := by
    rw [← Measure.restrict_apply_univ]
    rfl
  have hr : reverseBlock ⁻¹' freeBlockOrdered m = strictlyOrderedBridges (m + 1) := by
    ext Z
    simp only [freeBlockOrdered, mem_preimage, reverseBlock_reverseBlock]
  have hEq : (independentUnitBridges (x ∘ Fin.rev) (y ∘ Fin.rev))
      (strictlyOrderedBridges (m + 1)) = μ (freeBlockOrdered m) := by
    rw [show μ = (independentUnitBridges (x ∘ Fin.rev) (y ∘ Fin.rev)).map reverseBlock from
      (independentUnitBridges_reverse x y).symm,
      Measure.map_apply (continuous_reverseBlock m).measurable (isOpen_freeBlockOrdered m).measurableSet, hr]
  rw [nonintersectingUnitBridgeMeasure, Measure.map_smul _ (continuous_reverseBlock m).measurable.aemeasurable, hEq,
    ← hr, ← Measure.restrict_map (continuous_reverseBlock m).measurable
      (isOpen_freeBlockOrdered m).measurableSet, independentUnitBridges_reverse]
  ext1 S _
  rw [Measure.coe_nnreal_smul_apply, Measure.smul_apply, hMass,
    ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hPos.ne', measure_ne_top _ _⟩),
    ENNReal.coe_toNNReal (measure_ne_top _ _), smul_eq_mul]
  rfl

end

end SixVertexJams.LineEnsemble
