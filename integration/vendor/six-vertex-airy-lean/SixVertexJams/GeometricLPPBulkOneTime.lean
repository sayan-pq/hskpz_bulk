import SixVertexJams.GeometricLPPBulkLimit
import SixVertexJams.GeometricBulkExitLower

/-!
# The one-time bulk limit supplies the geometric continuation quantiles
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem HasOneTimeBulkExitLimit.of_bandComparison
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    {hd : ENNReal.ofReal q * ENNReal.ofReal q < 1} :
    HasOneTimeBulkExitLimit q hd := by
  intro sizes exits t hSize hTime
  let E (f : Unit → ℝ) := f ()
  have hE : Continuous E := continuous_apply ()
  let L := limitingBulkObservationLaw A (fun _ : Unit => t)
  refine ⟨L.map hE.measurable.aemeasurable, ?_⟩
  let a (n : ℕ) (_ : Unit) := exits n
  have ht (i : Unit) : Tendsto (fun n => exitTime q (sizes n) (a n i)) atTop (𝓝 t) := hTime
  have h := tendsto_geometricBulkObservationLaw_of_bandComparison hA hq h₁ hGap sizes a
    (fun _ => t) hSize ht (Eventually.of_forall fun _ _ _ _ _ => rfl)
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hE).congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  unfold geometricBulkObservationLaw
  change (Measure.map _ _).map E = _
  rw [Measure.map_map hE.measurable (measurable_of_countable _)]
  rfl

end

end SixVertexJams.GeometricLPP
