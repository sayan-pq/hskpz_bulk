import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Conditional kernels for the anchor observables in Lou, Theorem 3.1. -/

namespace HalfSpaceTower

open MeasureTheory ProbabilityTheory

variable {Shape Pattern Boundary : Type*}
  [MeasurableSpace Shape] [MeasurableSpace Pattern] [MeasurableSpace Boundary]

/-- A common conditional pattern kernel induces a common conditional boundary
kernel by applying the measurable map from patterns to boundary data. -/
theorem compProd_map_boundary (μ : Measure Shape) [SFinite μ]
    (K : Kernel Shape Pattern) [IsSFiniteKernel K]
    {boundary : Pattern → Boundary} (hb : Measurable boundary) :
    (μ ⊗ₘ K).map (fun p => (p.1, boundary p.2)) =
      μ ⊗ₘ K.map boundary := by
  have hm : Measurable (fun p : Shape × Pattern => (p.1, boundary p.2)) :=
    measurable_fst.prodMk (hb.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  congr with shape
  rw [Kernel.map_apply' K hb shape (measurable_prodMk_left hs)]
  rfl

/-- If both boundary observables are the same measurable function of their
anchors, the deterministic kernel works for both laws. This covers a one-site
diagonal box, whose passage and partition data are its single weight. -/
theorem common_deterministic_boundary (full half : Measure Shape)
    [SFinite full] [SFinite half] {boundary : Shape → Boundary}
    (hb : Measurable boundary) :
    ∃ K : Kernel Shape Boundary, IsMarkovKernel K ∧
      full.map (fun a => (a, boundary a)) = full ⊗ₘ K ∧
      half.map (fun a => (a, boundary a)) = half ⊗ₘ K := by
  have hm : Measurable (fun a : Shape => (a, boundary a)) := measurable_id.prodMk hb
  refine ⟨Kernel.deterministic boundary hb, inferInstance, ?_, ?_⟩
  all_goals
    ext s hs
    rw [Measure.map_apply hm hs, Measure.compProd_apply hs]
    simp_rw [Kernel.deterministic_apply hb, Measure.dirac_apply' _
      (measurable_prodMk_left hs)]
    rw [← lintegral_indicator_one (hm hs)]
    rfl

#print axioms compProd_map_boundary
#print axioms common_deterministic_boundary

end HalfSpaceTower
