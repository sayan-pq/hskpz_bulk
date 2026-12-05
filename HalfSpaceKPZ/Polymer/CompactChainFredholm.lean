module

public import HalfSpaceKPZ.Polymer.CompactChainLabelled

/-! # Fredholm determinant for compact scalar cut pairings -/

noncomputable section

public section

open MeasureTheory Set Matrix

namespace HalfSpaceKPZ.Polymer

/-- The reference observation measure on a fixed compact spatial window. -/
@[expose] def compactLabelledMeasure (k : ℕ) (C : Set ℝ) : Measure (Fin (k+1) × C) :=
  labelledTimeMeasure (fun _ ↦ compactSpatialMeasure C C)

/-- The labelled extended kernel constructed from the cut scalar chain. -/
@[expose] def compactLabelledKernel {n : ℕ} (k : ℕ) (C : Set ℝ)
    (K : ℕ → ℝ → ℝ → ℝ) (F G : Fin n → ℝ → ℝ) :
    (Fin (k+1) × C) → (Fin (k+1) × C) → ℝ :=
  compactExtendedKernel (compactLabelledMeasure k C) (labelledStepKernel (fun j x y ↦ K j x.val y.val))
    k (fun i ↦ labelledMode 0 (F i ∘ Subtype.val)) (fun i ↦ labelledMode k (G i ∘ Subtype.val))

/-- The absence of points outside these spatial cuts is the gap event. -/
@[expose] def labelledSpatialGap {k : ℕ} {C : Set ℝ} (S : ℕ → Set ℝ) :
    Set (Fin (k+1) × C) :=
  {p | (p.2 : ℝ) ∉ S p.1.val}

theorem measurableSet_labelledSpatialGap {k : ℕ} {C : Set ℝ}
    (S : ℕ → Set ℝ) (mS : ∀ j, MeasurableSet (S j)) :
    MeasurableSet (labelledSpatialGap (k := k) (C := C) S) := by
  rw [show labelledSpatialGap (k := k) (C := C) S =
      ⋃ i : Fin (k+1), {i} ×ˢ (Subtype.val ⁻¹' (S i.val)ᶜ : Set C) by
    ext p
    simp [labelledSpatialGap]]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (measurable_subtypeVal (mS i.val).compl)

private theorem compactSpatialMeasure_restrict {C S : Set ℝ}
    (mC : MeasurableSet C) (mS : MeasurableSet S) :
    (compactSpatialMeasure C C).restrict (Subtype.val ⁻¹' S) = compactSpatialMeasure C (S ∩ C) := by
  have he : Subtype.val '' (Subtype.val ⁻¹' S : Set C) = S ∩ C := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
  rw [compactSpatialMeasure, (MeasurableEmbedding.subtypeVal mC).restrict_comap,
    he, Measure.restrict_restrict (mS.inter mC), inter_assoc, inter_self, compactSpatialMeasure]

/-- For any measurable spatial cuts on the compact window, the labelled
Fredholm determinant is exactly the corresponding scalar determinant ratio. -/
theorem gramFredholmDet_compactLabelledKernel {n : ℕ} (k : ℕ) {C : Set ℝ}
    (hC : IsCompact C) (hCne : C.Nonempty) (S : ℕ → Set ℝ) (mS : ∀ j, MeasurableSet (S j))
    (K : ℕ → ℝ → ℝ → ℝ) (cK : ∀ j, Continuous (Function.uncurry (K j)))
    (F G : Fin n → ℝ → ℝ) (cF : ∀ i, Continuous (F i)) (cG : ∀ i, Continuous (G i))
    (hNZ : (compactChainPairing (fun _ ↦ C) K F k G).det ≠ 0) :
    gramFredholmDet ((compactLabelledMeasure k C).restrict (labelledSpatialGap S))
      (compactLabelledKernel k C K F G) =
      (compactChainPairing (fun j ↦ S j ∩ C) K F k G).det /
        (compactChainPairing (fun _ ↦ C) K F k G).det := by
  let _ : MetricSpace (Fin (k+1) × C) := TopologicalSpace.metrizableSpaceMetric _
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let _ : Nonempty C := hCne.to_subtype
  let _ : LinearOrder (Fin (k+1) × C) := LinearOrder.lift' toLex toLex.injective
  let μ := compactLabelledMeasure k C
  let _ : IsFiniteMeasure μ :=
    @labelledTimeMeasure_isFiniteMeasure C _ k (fun _ ↦ compactSpatialMeasure C C)
      (fun _ ↦ compactSpatialMeasure_isFiniteMeasure hC)
  let T := labelledSpatialGap (k := k) (C := C) S
  let B := labelledStepKernel (k := k) (fun j (x y : C) ↦ K j x.val y.val)
  let F₀ (i : Fin n) := labelledMode (X := C) (k := k) 0 (F i ∘ Subtype.val)
  let G₀ (i : Fin n) := labelledMode (X := C) (k := k) k (G i ∘ Subtype.val)
  have hK (j : ℕ) : Continuous (Function.uncurry (fun x y : C ↦ K j x.val y.val)) :=
    (cK j).comp (continuous_subtypeVal.prodMap continuous_subtypeVal)
  have hA : propagationPairing μ B k F₀ G₀ = (compactChainPairing (fun _ ↦ C) K F k G)ᵀ :=
    propagationPairing_compactChainPairing hC (fun _ ↦ C) (fun _ ↦ Subset.rfl) K cK F G cF cG
  have hCut : μ.restrict Tᶜ = labelledTimeMeasure (fun j ↦ compactSpatialMeasure C (S j ∩ C)) := by
    have he : Tᶜ = {p : Fin (k+1) × C | p.2.val ∈ S p.1.val} := by ext p; simp [T,labelledSpatialGap]
    rw [he]
    let S₀ (j : ℕ) : Set C := Subtype.val ⁻¹' S j
    have hMeas : MeasurableSet {p : Fin (k+1) × C | p.2 ∈ S₀ p.1.val} :=
      he ▸ (measurableSet_labelledSpatialGap (k := k) (C := C) S mS).compl
    change (labelledTimeMeasure (k := k) (fun _ ↦ compactSpatialMeasure C C)).restrict
      {p : Fin (k+1) × C | p.2 ∈ S₀ p.1.val} = _
    rw [labelledTimeMeasure_restrict (fun _ ↦ compactSpatialMeasure C C) S₀ hMeas]
    congr 1
    funext j
    exact compactSpatialMeasure_restrict hC.measurableSet (mS j)
  have hAK : propagationPairing (μ.restrict Tᶜ) B k F₀ G₀ =
      (compactChainPairing (fun j ↦ S j ∩ C) K F k G)ᵀ := by
    rw [hCut]
    exact propagationPairing_compactChainPairing hC (fun j ↦ S j ∩ C)
      (fun _ ↦ inter_subset_right) K cK F G cF cG
  have hEM := gramFredholmDet_compactExtendedKernel μ (T := T) (measurableSet_labelledSpatialGap S mS)
    B (continuous_labelledStepKernel _ hK) k (fun p ↦ p.1.val)
    (fun p ↦ Nat.le_of_lt_succ p.1.isLt)
    (fun p q h ↦ by
      change Prod.Lex (· < ·) (· < ·) p q
      exact Prod.Lex.left p.2 q.2 h)
    (fun x y h ↦ ite_eq_right h) F₀ G₀
    (fun i ↦ continuous_labelledMode _ _ ((cF i).comp continuous_subtypeVal))
    (fun i ↦ continuous_labelledMode _ _ ((cG i).comp continuous_subtypeVal))
    (by rwa [hA, Matrix.det_transpose])
  rw [hA, hAK, Matrix.det_transpose, Matrix.det_transpose] at hEM
  exact hEM

end HalfSpaceKPZ.Polymer
