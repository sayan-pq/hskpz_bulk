module

public import HalfSpaceKPZ.Polymer.HermiteCompactCountWeights
public import HalfSpaceKPZ.Polymer.CompactEynardMehtaWeights
public import HalfSpaceKPZ.Polymer.CompactChainFredholm
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity

/-! # The exact compact-window OU count Fredholm determinant -/

noncomputable section
public section

open Filter Finset MeasureTheory Set Matrix
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem weightedLabelledBackward_succ_last {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) (K : ℕ → X → X → ℝ) (u : X → ℝ) (m j : ℕ) (x : X) :
    labelledBackward μ K u (m+1) j x =
      labelledBackward μ K (fun z ↦ ∫ y, K (j+m) z y*u y ∂μ (j+m+1)) m j x := by
  induction m generalizing j x with
  | zero => rfl
  | succ m ih =>
    change (∫ y, K j x y*labelledBackward μ K u (m+1) (j+1) y ∂μ (j+1)) =
      ∫ y, K j x y*labelledBackward μ K
        (fun z ↦ ∫ v, K (j+(m+1)) z v*u v ∂μ (j+(m+1)+1)) m (j+1) y ∂μ (j+1)
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [ih (j+1) y,show j+1+m = j+(m+1) by omega]

private theorem finiteMeasureChainPairing_transpose {n : ℕ}
    (μ : ℕ → Measure ℝ) (K : ℕ → ℝ → ℝ → ℝ) (F G : Fin n → ℝ → ℝ) (k : ℕ) :
    (finiteMeasureChainPairing μ K F k G)ᵀ =
      Matrix.of (fun i j ↦ ∫ x, F i x*labelledBackward μ K (G j) k 0 x ∂μ 0) := by
  induction k generalizing G with
  | zero => ext i j; simp only [finiteMeasureChainPairing,transpose_apply,Matrix.of_apply,labelledBackward,mul_comm]
  | succ k ih =>
    rw [finiteMeasureChainPairing,ih]
    ext i j
    simp only [Matrix.of_apply,weightedLabelledBackward_succ_last (m := k) (j := 0),Nat.zero_add]
    have he : (fun z ↦ ∫ y, G j y*K k z y ∂μ (k+1)) =
        (fun z ↦ ∫ y, K k z y*G j y ∂μ (k+1)) := by
      funext z
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [he]

private theorem labelledBackward_transport_compact {C : Set ℝ} (mC : MeasurableSet C)
    (μ : ℕ → Measure C) (ν : ℕ → Measure ℝ) (h : ∀ j, (μ j).map Subtype.val = ν j)
    (K : ℕ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (m j : ℕ) (x : C) :
    labelledBackward μ (fun (k : ℕ) (a b : C) ↦ K k a.val b.val) (u ∘ Subtype.val) m j x =
      labelledBackward ν K u m j x.val := by
  induction m generalizing j x with
  | zero => rfl
  | succ m ih =>
    simp only [labelledBackward,ih]
    have hi := (MeasurableEmbedding.subtypeVal mC).integral_map (μ := μ (j+1))
      (fun y ↦ K j x.val y*labelledBackward ν K u m (j+1) y)
    rw [h] at hi
    exact hi.symm

private theorem compactLabelledMeasure_withDensity {k : ℕ} {C : Set ℝ}
    (w : ℕ → ℝ → ℝ) (mw : ∀ j, Measurable (w j)) :
    (compactLabelledMeasure k C).withDensity (fun p : Fin (k+1) × C ↦ ENNReal.ofReal (w p.1.val p.2.val)) =
      labelledTimeMeasure (fun j ↦ (compactSpatialMeasure C C).withDensity (fun x : C ↦ ENNReal.ofReal (w j x.val))) := by
  let f (p : Fin (k+1) × C) := ENNReal.ofReal (w p.1.val p.2.val)
  have mf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro j
    exact ((mw j.val).comp measurable_subtypeVal).ennreal_ofReal
  unfold compactLabelledMeasure labelledTimeMeasure
  rw [← Measure.sum_fintype,withDensity_sum,Measure.sum_fintype]
  apply sum_congr rfl
  intro j _
  have hP : MeasurePreserving (Prod.mk j) (compactSpatialMeasure C C)
      ((compactSpatialMeasure C C).map (Prod.mk j)) := ⟨measurable_prodMk_left,rfl⟩
  exact (map_withDensity_of_comp hP f mf).symm

private theorem weightedCompactSpatialMeasure_map {C : Set ℝ} (hC : IsCompact C)
    (w : ℕ → ℝ → ℝ) (mw : ∀ j, Measurable (w j)) (j : ℕ) :
    ((compactSpatialMeasure C C).withDensity (fun x : C ↦ ENNReal.ofReal (w j x.val))).map Subtype.val =
      compactOUWeightedMeasure C w j := by
  have he : MeasurePreserving Subtype.val (compactSpatialMeasure C C) (volume.restrict C) :=
    ⟨measurable_subtypeVal,compactSpatialMeasure_map hC.measurableSet Subset.rfl⟩
  exact map_withDensity_of_comp he (fun x ↦ ENNReal.ofReal (w j x)) (mw j).ennreal_ofReal

private theorem weightedPropagationPairing_eq {n k : ℕ} {C : Set ℝ} (hC : IsCompact C)
    (w : ℕ → ℝ → ℝ) (mw : ∀ j, Measurable (w j)) (hw : ∀ j x, w j x ≤ 1)
    (K : ℕ → ℝ → ℝ → ℝ) (cK : ∀ j, Continuous (Function.uncurry (K j)))
    (F G : Fin n → ℝ → ℝ) (cF : ∀ i, Continuous (F i)) (cG : ∀ i, Continuous (G i)) :
    propagationPairing ((compactLabelledMeasure k C).withDensity
      (fun p : Fin (k+1) × C ↦ ENNReal.ofReal (w p.1.val p.2.val)))
      (labelledStepKernel (fun j x y ↦ K j x.val y.val)) k
      (fun i ↦ labelledMode 0 (F i ∘ Subtype.val)) (fun i ↦ labelledMode k (G i ∘ Subtype.val)) =
      (finiteMeasureChainPairing (compactOUWeightedMeasure C w) K F k G)ᵀ := by
  let _ := isCompact_iff_compactSpace.mp hC
  let ν (j : ℕ) := (compactSpatialMeasure C C).withDensity (fun x : C ↦ ENNReal.ofReal (w j x.val))
  let _ : IsFiniteMeasure (compactSpatialMeasure C C) := compactSpatialMeasure_isFiniteMeasure hC
  let _ : ∀ j, IsFiniteMeasure (ν j) := fun j ↦ isFiniteMeasure_of_le (compactSpatialMeasure C C) (by
    calc ν j ≤ (compactSpatialMeasure C C).withDensity 1 := withDensity_mono
          (Filter.Eventually.of_forall fun x ↦ by simpa using ENNReal.ofReal_le_ofReal (hw j x.val))
         _ = _ := withDensity_one)
  have hK (j : ℕ) : Continuous (Function.uncurry (fun x y : C ↦ K j x.val y.val)) :=
    (cK j).comp (continuous_subtypeVal.prodMap continuous_subtypeVal)
  rw [compactLabelledMeasure_withDensity w mw,propagationPairing_labelled _ _ hK _ _
    (fun i ↦ (cF i).comp continuous_subtypeVal) (fun i ↦ (cG i).comp continuous_subtypeVal),
    finiteMeasureChainPairing_transpose]
  ext i j
  simp only [Matrix.of_apply,Function.comp_apply]
  change (∫ x : C, F i x.val*
    labelledBackward ν (fun l (a b : C) ↦ K l a.val b.val) (G j ∘ Subtype.val) k 0 x ∂ν 0) = _
  simp_rw [labelledBackward_transport_compact hC.measurableSet ν _ (weightedCompactSpatialMeasure_map hC w mw)]
  have hi := (MeasurableEmbedding.subtypeVal hC.measurableSet).integral_map (μ := ν 0)
    (fun x ↦ F i x*labelledBackward (compactOUWeightedMeasure C w) K (G j) k 0 x)
  rw [weightedCompactSpatialMeasure_map hC w mw] at hi
  exact hi.symm

/-- The exact weighted Fredholm determinant on the compact labelled
space equals the corresponding ratio of scalar propagation pairings. -/
theorem gramFredholmDet_compactLabelledKernel_weighted {n : ℕ} (k : ℕ) {C : Set ℝ}
    (hC : IsCompact C) (hCne : C.Nonempty) (w : ℕ → ℝ → ℝ)
    (mw : ∀ j, Measurable (w j)) (hw₀ : ∀ j x, 0 ≤ w j x) (hw₁ : ∀ j x, w j x ≤ 1)
    (K : ℕ → ℝ → ℝ → ℝ) (cK : ∀ j, Continuous (Function.uncurry (K j)))
    (F G : Fin n → ℝ → ℝ) (cF : ∀ i, Continuous (F i)) (cG : ∀ i, Continuous (G i))
    (hNZ : (compactChainPairing (fun _ ↦ C) K F k G).det ≠ 0) :
    gramFredholmDet ((compactLabelledMeasure k C).withDensity
      (fun p : Fin (k+1) × C ↦ ENNReal.ofReal (1-w p.1.val p.2.val)))
      (compactLabelledKernel k C K F G) =
      (finiteMeasureChainPairing (compactOUWeightedMeasure C w) K F k G).det /
        (compactChainPairing (fun _ ↦ C) K F k G).det := by
  let _ : MetricSpace (Fin (k+1) × C) := TopologicalSpace.metrizableSpaceMetric _
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let _ : Nonempty C := hCne.to_subtype
  let _ : LinearOrder (Fin (k+1) × C) := LinearOrder.lift' toLex toLex.injective
  let μ := compactLabelledMeasure k C
  let _ : ∀ j : ℕ, IsFiniteMeasure (compactSpatialMeasure C C) := fun _ ↦ compactSpatialMeasure_isFiniteMeasure hC
  let _ : IsFiniteMeasure μ := labelledTimeMeasure_isFiniteMeasure _
  let d (p : Fin (k+1) × C) := 1-w p.1.val p.2.val
  have md : Measurable d := by
    apply measurable_from_prod_countable_right
    intro j
    exact measurable_const.sub ((mw j.val).comp measurable_subtypeVal)
  let B := labelledStepKernel (k := k) (fun j (x y : C) ↦ K j x.val y.val)
  let F₀ (i : Fin n) := labelledMode (X := C) (k := k) 0 (F i ∘ Subtype.val)
  let G₀ (i : Fin n) := labelledMode (X := C) (k := k) k (G i ∘ Subtype.val)
  have hK (j : ℕ) : Continuous (Function.uncurry (fun x y : C ↦ K j x.val y.val)) :=
    (cK j).comp (continuous_subtypeVal.prodMap continuous_subtypeVal)
  have hA : propagationPairing μ B k F₀ G₀ = (compactChainPairing (fun _ ↦ C) K F k G)ᵀ :=
    propagationPairing_compactChainPairing hC (fun _ ↦ C) (fun _ ↦ Subset.rfl) K cK F G cF cG
  have hAK : propagationPairing (μ.withDensity (fun p ↦ ENNReal.ofReal (1-d p))) B k F₀ G₀ =
      (finiteMeasureChainPairing (compactOUWeightedMeasure C w) K F k G)ᵀ := by
    simp only [d,sub_sub_cancel]
    exact weightedPropagationPairing_eq hC w mw hw₁ K cK F G cF cG
  have h := gramFredholmDet_compactExtendedKernel_weighted μ d md (fun p ↦ sub_nonneg.mpr (hw₁ _ _))
    (fun p ↦ sub_le_self _ (hw₀ _ _)) B (continuous_labelledStepKernel _ hK) k (fun p ↦ p.1.val)
    (fun p ↦ Nat.le_of_lt_succ p.1.isLt)
    (fun p q h ↦ by
      change Prod.Lex (· < ·) (· < ·) p q
      exact Prod.Lex.left p.2 q.2 h)
    (fun x y h ↦ ite_eq_right h) F₀ G₀
    (fun i ↦ continuous_labelledMode _ _ ((cF i).comp continuous_subtypeVal))
    (fun i ↦ continuous_labelledMode _ _ ((cG i).comp continuous_subtypeVal))
    (by rwa [hA,Matrix.det_transpose])
  rw [hA,hAK,Matrix.det_transpose,Matrix.det_transpose] at h
  exact h

end HalfSpaceKPZ.Polymer
