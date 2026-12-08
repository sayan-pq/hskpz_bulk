import SixVertexJams.ArcticEdgeLimits
import SixVertexJams.AiryUniqueness
import SixVertexJams.RealConvolutionRigidity

/-!
# Calibration of the Airy probe by a one-point limit

A model with the already identified one-point Airy marginal fixes the
independent shift by convolution rigidity. Its continuum probe identity
then gives the same expectation for the unique Airy law.
-/

namespace SixVertexJams.LineEnsemble

open MeasureTheory Filter Set Probe Brownian
open scoped ENNReal Topology MeasureTheory

noncomputable section

private def topAtZero (L : Ensemble) : ℝ := L 0 0

private theorem measurable_topAtZero : Measurable topAtZero := measurable_eval 0 0

private theorem map_topAtZero_of_parabolicAiryShift (A : Measure Ensemble) [SFinite A]
    (C : Measure ℝ) [SFinite C] :
    (((A.prod C).map parabolicAiryShift).map topAtZero) = (A.map topAtZero) ∗ C := by
  have hProd : (A.map topAtZero).prod C = (A.prod C).map (Prod.map topAtZero id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map A C measurable_topAtZero (measurable_id (α := ℝ))
  rw [Measure.map_map measurable_topAtZero measurable_parabolicAiryShift, Measure.conv, hProd,
    Measure.map_map measurable_add (measurable_topAtZero.prodMap measurable_id)]
  congr 1
  funext z
  simp [topAtZero, parabolicAiryShift, parabolaPath, Function.comp_apply]

/-- One-point identification at time zero forces the independent shift of
the Aggarwal–Huang conclusion to vanish. -/
theorem eq_parabolicAiry_of_same_topAtZero
    (μ A : ProbabilityMeasure Ensemble) (C : ProbabilityMeasure ℝ)
    (h : (μ : Measure Ensemble) = ((A : Measure Ensemble).prod (C : Measure ℝ)).map parabolicAiryShift)
    (hPoint : (μ : Measure Ensemble).map (fun L : Ensemble => L 0 0) =
      (A : Measure Ensemble).map (fun L : Ensemble => L 0 0)) :
    (μ : Measure Ensemble) = (A : Measure Ensemble).map parabolicAiry := by
  change (μ : Measure Ensemble).map topAtZero = (A : Measure Ensemble).map topAtZero at hPoint
  rw [h, map_topAtZero_of_parabolicAiryShift] at hPoint
  haveI : IsProbabilityMeasure ((A : Measure Ensemble).map topAtZero) :=
    Measure.isProbabilityMeasure_map measurable_topAtZero.aemeasurable
  have hC := convolution_eq_self_right_eq_dirac _ _ hPoint
  rw [h, hC, Measure.prod_dirac, Measure.map_map measurable_parabolicAiryShift measurable_prodMk_right]
  congr 1
  funext L i
  simp [parabolicAiry, parabolicAiryShift]

/-- Equation (6.6) follows from one calibrating subsequence whose top
marginal at the origin has been identified as the Airy marginal. -/
theorem lintegral_AiryProbe_eq_one_of_calibrating_subsequence (P : Spectral.Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hU : ∀ j, 0 < u j) {v : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun j => arcticEnsembleLaw P (N j) (u j)) atTop (𝓝 μ))
    (hG : HasBrownianGibbs 2 (μ : Measure Ensemble))
    (A : ProbabilityMeasure Ensemble) (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hPoint : (μ : Measure Ensemble).map (fun L : Ensemble => L 0 0) =
      (A : Measure Ensemble).map (fun L : Ensemble => L 0 0))
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
      ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) = 1 := by
  obtain ⟨A', hA', C, hShift⟩ := arcticEnsembleLimit_exists_parabolicAiryShift P hN hv hu hμ hG
  have hLaw := Airy.stationaryAiryLaw_unique hA' hA
  rw [hLaw] at hShift
  have hEq := eq_parabolicAiry_of_same_topAtZero μ A C hShift hPoint
  have ht : (topMarginal μ : Measure ContinuousPath) =
      (A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath) := by
    change ((μ : Measure Ensemble).map (fun L : Ensemble => L 0)) = _
    rw [hEq, Measure.map_map (measurable_pi_apply 0) measurable_parabolicAiry]
    rfl
  rw [← ht]
  exact arcticEnsembleLimit_probe_expectation P hN hU hv hu hr hμ

end

end SixVertexJams.LineEnsemble
