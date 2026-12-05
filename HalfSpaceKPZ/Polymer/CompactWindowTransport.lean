module

public import HalfSpaceKPZ.Polymer.CompactChainFredholm

/-! # Real-line realization of the compact observation window -/

noncomputable section

public section

open Set MeasureTheory Matrix

namespace HalfSpaceKPZ.Polymer

/-- A constant spatial measure gives the product with counting measure on labels. -/
theorem labelledTimeMeasure_const_eq_prod {X : Type*} [MeasurableSpace X]
    (k : ℕ) (ν : Measure X) [SFinite ν] :
    labelledTimeMeasure (k := k) (fun _ ↦ ν) = (Measure.count : Measure (Fin (k+1))).prod ν := by
  rw [labelledTimeMeasure, ← Measure.sum_fintype, Measure.count, Measure.prod_sum_left]
  simp_rw [Measure.dirac_prod]

theorem compactLabelledMeasure_isFiniteMeasure (k : ℕ) {C : Set ℝ} (hC : IsCompact C) :
    IsFiniteMeasure (compactLabelledMeasure k C) := by
  exact @labelledTimeMeasure_isFiniteMeasure C _ k (fun _ ↦ compactSpatialMeasure C C)
    (fun _ ↦ compactSpatialMeasure_isFiniteMeasure hC)

/-- Spatial restriction to a compact set commutes with embedding its
labelled measure back into the full observation space. -/
theorem measurePreserving_compactLabelledMeasure (k : ℕ) {C : Set ℝ} (mC : MeasurableSet C) :
    MeasurePreserving (fun p : Fin (k+1) × C ↦ (p.1,p.2.val)) (compactLabelledMeasure k C)
      (((Measure.count : Measure (Fin (k+1))).prod (volume : Measure ℝ)).restrict {p | p.2 ∈ C}) := by
  let f (p : Fin (k+1) × C) : Fin (k+1) × ℝ := (p.1,p.2.val)
  have mf : Measurable f := measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd)
  refine ⟨mf,?_⟩
  have h₁ : (((Measure.count : Measure (Fin (k+1))).prod (volume : Measure ℝ)).restrict {p | p.2 ∈ C}) =
      labelledTimeMeasure (fun _ ↦ volume.restrict C) := by
    rw [← labelledTimeMeasure_const_eq_prod]
    exact labelledTimeMeasure_restrict _ (fun _ ↦ C) (mC.preimage measurable_snd)
  rw [h₁,compactLabelledMeasure,labelledTimeMeasure,labelledTimeMeasure,← Measure.sum_fintype,
    ← Measure.sum_fintype,Measure.map_sum mf.aemeasurable]
  congr 1
  funext j
  rw [Measure.map_map mf (show Measurable (Prod.mk j : C → Fin (k+1) × C) from measurable_prodMk_left)]
  change Measure.map (Prod.mk j ∘ Subtype.val) (compactSpatialMeasure C C) = _
  rw [← Measure.map_map (show Measurable (Prod.mk j : ℝ → Fin (k+1) × ℝ) from measurable_prodMk_left) measurable_subtypeVal,
    compactSpatialMeasure_map mC Subset.rfl]

/-- Cut restrictions of the compact labelled measure have the corresponding
real-line measure under the same embedding. -/
theorem measurePreserving_compactLabelledMeasure_restrict (k : ℕ) {C : Set ℝ} (mC : MeasurableSet C)
    {T : Set (Fin (k+1) × ℝ)} (mT : MeasurableSet T) :
    MeasurePreserving (fun p : Fin (k+1) × C ↦ (p.1,p.2.val))
      ((compactLabelledMeasure k C).restrict ((fun p : Fin (k+1) × C ↦ (p.1,p.2.val)) ⁻¹' T))
      ((((Measure.count : Measure (Fin (k+1))).prod (volume : Measure ℝ)).restrict T).restrict {p | p.2 ∈ C}) := by
  have h := measurePreserving_compactLabelledMeasure k mC
  refine ⟨h.measurable,?_⟩
  rw [← Measure.restrict_map h.measurable mT, h.map_eq]
  have hWin : MeasurableSet {p : Fin (k+1) × ℝ | p.2 ∈ C} := mC.preimage measurable_snd
  rw [Measure.restrict_restrict mT, Measure.restrict_restrict hWin, inter_comm]

end HalfSpaceKPZ.Polymer
