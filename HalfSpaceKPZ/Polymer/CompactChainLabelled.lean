module

public import HalfSpaceKPZ.Polymer.LabelledTimePairing
public import HalfSpaceKPZ.Polymer.CompactChainAndreief

/-! # Scalar cut pairings on a compact labelled space -/

noncomputable section

public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem labelledBackward_succ_last {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) (K : ℕ → X → X → ℝ) (u : X → ℝ) (m j : ℕ) (x : X) :
    labelledBackward μ K u (m+1) j x =
      labelledBackward μ K (fun z ↦ ∫ y, K (j+m) z y * u y ∂μ (j+m+1)) m j x := by
  induction m generalizing j x with
  | zero => rfl
  | succ m ih =>
    change (∫ y, K j x y * labelledBackward μ K u (m+1) (j+1) y ∂μ (j+1)) =
      ∫ y, K j x y * labelledBackward μ K
        (fun z ↦ ∫ v, K (j+(m+1)) z v * u v ∂μ (j+(m+1)+1)) m (j+1) y ∂μ (j+1)
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [ih (j+1) y, show j+1+m = j+(m+1) by omega]

/-- The backward application of the scalar kernels gives the transpose of the
pairing used in the iterated Andréief formula. -/
theorem compactChainPairing_transpose_eq_labelledBackward {n : ℕ}
    (S : ℕ → Set ℝ) (K : ℕ → ℝ → ℝ → ℝ) (F G : Fin n → ℝ → ℝ) (k : ℕ) :
    (compactChainPairing S K F k G)ᵀ =
      Matrix.of (fun i j ↦ ∫ x in S 0, F i x *
        labelledBackward (fun j ↦ volume.restrict (S j)) K (G j) k 0 x) := by
  induction k generalizing G with
  | zero =>
    ext i j
    simp only [compactChainPairing, transpose_apply, Matrix.of_apply, labelledBackward, mul_comm]
  | succ k ih =>
    rw [compactChainPairing, ih]
    ext i j
    simp only [Matrix.of_apply, labelledBackward_succ_last (m := k) (j := 0), Nat.zero_add]
    have he : (fun z ↦ ∫ y in S (k+1), G j y * K k z y) =
        (fun z ↦ ∫ y in S (k+1), K k z y * G j y) := by
      funext z
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [he]

/-- A spatial cut inside a fixed compact set, realized as a measure on that compact set. -/
@[expose] def compactSpatialMeasure (C S : Set ℝ) : Measure C :=
  Measure.comap Subtype.val (volume.restrict S)

theorem compactSpatialMeasure_map {C S : Set ℝ} (mC : MeasurableSet C) (hS : S ⊆ C) :
    (compactSpatialMeasure C S).map Subtype.val = volume.restrict S := by
  rw [compactSpatialMeasure, (MeasurableEmbedding.subtypeVal mC).map_comap, Subtype.range_coe,
    Measure.restrict_restrict mC, inter_eq_right.mpr hS]

theorem compactSpatialMeasure_isFiniteMeasure {C S : Set ℝ} (hC : IsCompact C) :
    IsFiniteMeasure (compactSpatialMeasure C S) := by
  refine ⟨?_⟩
  rw [compactSpatialMeasure, (MeasurableEmbedding.subtypeVal hC.measurableSet).comap_apply,
    image_univ, Subtype.range_coe]
  exact (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := S) C).trans_lt hC.measure_lt_top

private theorem labelledBackward_comp_subtypeVal {C : Set ℝ} (mC : MeasurableSet C)
    (S : ℕ → Set ℝ) (hS : ∀ j, S j ⊆ C) (K : ℕ → ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (m j : ℕ) (x : C) :
    labelledBackward (fun j ↦ compactSpatialMeasure C (S j))
      (fun j x y ↦ K j x.val y.val) (u ∘ Subtype.val) m j x =
      labelledBackward (fun j ↦ volume.restrict (S j)) K u m j x.val := by
  induction m generalizing j x with
  | zero => rfl
  | succ m ih =>
    simp only [labelledBackward, ih]
    have hi := (MeasurableEmbedding.subtypeVal mC).integral_map
      (μ := compactSpatialMeasure C (S (j+1)))
      (fun y ↦ K j x.val y * labelledBackward (fun j ↦ volume.restrict (S j)) K u m (j+1) y)
    rw [compactSpatialMeasure_map mC (hS _)] at hi
    exact hi.symm

/-- With each spatial cut inside the chosen compact set, the labelled
endpoint matrix is exactly the transpose of the existing cut pairing. -/
theorem propagationPairing_compactChainPairing {n k : ℕ}
    {C : Set ℝ} (hC : IsCompact C) (S : ℕ → Set ℝ) (hS : ∀ j, S j ⊆ C)
    (K : ℕ → ℝ → ℝ → ℝ) (cK : ∀ j, Continuous (Function.uncurry (K j)))
    (F G : Fin n → ℝ → ℝ) (cF : ∀ i, Continuous (F i)) (cG : ∀ i, Continuous (G i)) :
    propagationPairing (labelledTimeMeasure (k := k) (fun j ↦ compactSpatialMeasure C (S j)))
      (labelledStepKernel (fun j x y ↦ K j x.val y.val)) k
      (fun i ↦ labelledMode 0 (F i ∘ Subtype.val)) (fun i ↦ labelledMode k (G i ∘ Subtype.val)) =
      (compactChainPairing S K F k G)ᵀ := by
  let _ := isCompact_iff_compactSpace.mp hC
  let _ : ∀ j, IsFiniteMeasure (compactSpatialMeasure C (S j)) :=
    fun _ ↦ compactSpatialMeasure_isFiniteMeasure hC
  have hK (j : ℕ) : Continuous (Function.uncurry (fun x y : C ↦ K j x.val y.val)) :=
    (cK j).comp (continuous_subtypeVal.prodMap continuous_subtypeVal)
  rw [propagationPairing_labelled _ _ hK _ _ (fun i ↦ (cF i).comp continuous_subtypeVal)
      (fun i ↦ (cG i).comp continuous_subtypeVal), compactChainPairing_transpose_eq_labelledBackward]
  ext i j
  simp only [Matrix.of_apply,Function.comp_apply,
    labelledBackward_comp_subtypeVal hC.measurableSet S hS]
  have hi := (MeasurableEmbedding.subtypeVal hC.measurableSet).integral_map
    (μ := compactSpatialMeasure C (S 0))
    (fun x ↦ F i x * labelledBackward (fun j ↦ volume.restrict (S j)) K (G j) k 0 x)
  rw [compactSpatialMeasure_map hC.measurableSet (hS 0)] at hi
  exact hi.symm

end HalfSpaceKPZ.Polymer
