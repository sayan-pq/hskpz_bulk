module

public import HalfSpaceKPZ.Polymer.CompactBackwardModes
public import HalfSpaceKPZ.Polymer.CompactEynardMehta

/-! # Finite labelled observation measures and adjacent-time modes -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Each observation time carries its own spatial measure. -/
@[expose] def labelledTimeMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : ℕ → Measure X) : Measure (Fin (k+1) × X) :=
  ∑ j : Fin (k+1), (μ j.val).map (Prod.mk j)

instance labelledTimeMeasure_isFiniteMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : ℕ → Measure X) [∀ j, IsFiniteMeasure (μ j)] :
    IsFiniteMeasure (labelledTimeMeasure (k := k) μ) := by
  unfold labelledTimeMeasure
  infer_instance

/-- The successive-time kernel vanishes off the adjacent-time blocks. -/
@[expose] def labelledStepKernel {X : Type*} {k : ℕ} (K : ℕ → X → X → ℝ)
    (p q : Fin (k+1) × X) : ℝ :=
  if q.1.val = p.1.val+1 then K p.1.val p.2 q.2 else 0

/-- A spatial mode placed on one specified observation time. -/
@[expose] def labelledMode {X : Type*} {k : ℕ} (s : ℕ) (u : X → ℝ)
    (p : Fin (k+1) × X) : ℝ :=
  if p.1.val = s then u p.2 else 0

theorem continuous_labelledStepKernel {X : Type*} [TopologicalSpace X] {k : ℕ}
    (K : ℕ → X → X → ℝ) (cK : ∀ j, Continuous (Function.uncurry (K j))) :
    Continuous (Function.uncurry (labelledStepKernel (k := k) K)) := by
  let H (p : (Fin (k+1) × Fin (k+1)) × (X × X)) : ℝ :=
    if p.1.2.val = p.1.1.val+1 then K p.1.1.val p.2.1 p.2.2 else 0
  have hH : Continuous H := by
    apply continuous_prod_of_discrete_left.mpr
    intro j
    by_cases h : j.2.val = j.1.val+1
    · simp only [H,h,ite_true]
      exact cK j.1.val
    · simpa only [H,h,ite_false] using (continuous_const : Continuous (fun _ : X × X ↦ (0 : ℝ)))
  exact hH.comp (show Continuous (fun p : (Fin (k+1) × X) × (Fin (k+1) × X) ↦
    ((p.1.1,p.2.1),(p.1.2,p.2.2))) by fun_prop)

theorem continuous_labelledMode {X : Type*} [TopologicalSpace X] {k : ℕ} (s : ℕ)
    (u : X → ℝ) (cu : Continuous u) : Continuous (labelledMode (k := k) s u) := by
  apply continuous_prod_of_discrete_left.mpr
  intro j
  by_cases h : j.val = s
  · simpa only [labelledMode,h,ite_true] using cu
  · simpa only [labelledMode,h,ite_false] using (continuous_const : Continuous (fun _ : X ↦ (0 : ℝ)))

/-- An integral on the labelled measure sums the spatial integrals over time. -/
theorem integral_labelledTimeMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : ℕ → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    (f : Fin (k+1) × X → ℝ) (mf : Measurable f)
    (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    ∫ p, f p ∂labelledTimeMeasure μ = ∑ j : Fin (k+1), ∫ x, f (j,x) ∂μ j.val := by
  rw [labelledTimeMeasure, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_map (measurable_const.prodMk measurable_id).aemeasurable mf.aestronglyMeasurable
  · intro j _
    exact Integrable.of_bound mf.aestronglyMeasurable C (Eventually.of_forall hC)

/-- A spatial cut at each time restricts exactly that time's reference measure. -/
theorem labelledTimeMeasure_restrict {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : ℕ → Measure X) (S : ℕ → Set X)
    (h : MeasurableSet {p : Fin (k+1) × X | p.2 ∈ S p.1.val}) :
    (labelledTimeMeasure (k := k) μ).restrict {p | p.2 ∈ S p.1.val} =
      labelledTimeMeasure (fun j ↦ (μ j).restrict (S j)) := by
  simp only [labelledTimeMeasure, ← Measure.sum_fintype, Measure.restrict_sum _ h]
  congr 1
  funext j
  rw [Measure.restrict_map (f := Prod.mk j) (measurable_const.prodMk measurable_id) h]
  rfl

end HalfSpaceKPZ.Polymer
