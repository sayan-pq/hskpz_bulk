import Mathlib.MeasureTheory.Measure.Portmanteau

namespace SixVertexJams

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The open-set Portmanteau criterion written in the underlying measures. -/
theorem tendsto_probabilityMeasure_of_liminf_measure_open {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : ∀ G : Set X, IsOpen G →
      (μ : Measure X) G ≤ atTop.liminf fun n => (μs n : Measure X) G) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat
  intro G hG
  apply ENNReal.coe_le_coe.mp
  have hLiminf : (↑(atTop.liminf (fun n => μs n G)) : ℝ≥0∞) =
      atTop.liminf (fun n => (μs n : Measure X) G) := by
    have h := Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono
      (fun n => μs n G) ENNReal.continuous_coe.continuousAt
      (IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩) ⟨0, by simp⟩
    simpa only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using h
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hLiminf]
  exact h G hG

end SixVertexJams
