import SixVertexJams.GeometricLPPMeshLaws
import SixVertexJams.GeometricLPPBoundaryPrefix

/-!
# The independent Airy and Brownian finite-mesh limits
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory Probe Brownian LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem meshTotalLaw_limiting_eq_windowMeshLaw {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : ProbabilityMeasure Ensemble) (r c s : ℝ) {T : ℝ} (t : ι → Icc (-T) T) :
    meshTotalLaw c (limitingBoundaryObservationLaw (-r) 0 (fun i => (t i : ℝ)))
      (limitingBulkObservationLaw A (fun i => s * (t i : ℝ))) =
      Airy.brownianVariationalWindowMeshLaw A r T c s (Finset.univ.image t)
        (Finset.univ_nonempty.image t) := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  let B (b : ContinuousPath) (i : ι) := Real.sqrt 2 * b (t i) +
    (2 * (-r) * max (-(t i : ℝ)) 0 + 2 * 0 * max (t i : ℝ) 0)
  let D (l : Ensemble) (i : ι) := l 0 (s * (t i : ℝ)) - (s * (t i : ℝ))^2
  let h (z : (ι → ℝ) × (ι → ℝ)) := meshTotal c z
  let gap (l : Ensemble) := l 0 - parabolaPath
  let g (z : ContinuousPath × ContinuousPath) :=
    (Finset.univ.image t).sup' (Finset.univ_nonempty.image t) (deformedProbeWindow r T c s z)
  have hH : Measurable h := (continuous_meshTotal.comp (continuous_const.prodMk continuous_id)).measurable
  have hB : Measurable B := (continuous_pi fun i =>
    (continuous_const.mul (continuous_eval_const (t i : ℝ))).add continuous_const).measurable
  have hD : Measurable D := (continuous_pi fun i =>
    ((continuous_eval_const _).comp (continuous_apply 0)).sub continuous_const).measurable
  have hGap : Measurable gap := (measurable_pi_apply 0).sub measurable_const
  have hG : Measurable g := (Continuous.finset_sup'_apply (Finset.univ_nonempty.image t) fun x _ =>
    (continuous_eval_const x).comp (continuous_deformedProbeWindow_fixed r T c s)).measurable
  change ((twoSidedBrownianMeasure.map B).prod ((A : Measure Ensemble).map D)).map h =
    ((((A : Measure Ensemble).map gap).prod twoSidedBrownianMeasure)).map g
  rw [Measure.map_prod_map _ _ hB hD, Measure.map_map hH (hB.prodMap hD)]
  have hProd : (((A : Measure Ensemble).map gap).prod twoSidedBrownianMeasure) =
      ((A : Measure Ensemble).prod twoSidedBrownianMeasure).map (Prod.map gap id) := by
    rw [← Measure.map_prod_map _ _ hGap measurable_id, Measure.map_id]
  rw [hProd, Measure.map_map hG (hGap.prodMap measurable_id)]
  rw [← Measure.prod_swap, Measure.map_map (hH.comp (hB.prodMap hD)) measurable_swap]
  congr 1
  funext x
  change Finset.univ.sup' Finset.univ_nonempty (fun i => B x.2 i + c * D x.1 i) =
    (Finset.univ.image t).sup' (Finset.univ_nonempty.image t)
      (deformedProbeWindow r T c s (gap x.1, x.2))
  rw [Finset.sup'_image]
  congr 1
  funext i
  change Real.sqrt 2 * x.2 (t i) + (2 * (-r) * max (-(t i : ℝ)) 0 +
    2 * 0 * max (t i : ℝ) 0) + c * (x.1 0 (s * (t i : ℝ)) - (s * (t i : ℝ))^2) =
    c * (x.1 0 (s * (t i : ℝ)) - (s * (t i : ℝ))^2) +
      Real.sqrt 2 * x.2 (t i) - 2*r*max (-(t i : ℝ)) 0
  ring

end

end SixVertexJams.GeometricLPP
