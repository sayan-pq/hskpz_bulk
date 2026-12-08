import SixVertexJams.CurveEndpoints
import SixVertexJams.AFCurveDerivative
import SixVertexJams.AFMeanRejectionAsymptotic

/-!
# The arctic curve in all regimes

The same anti-diagonal reflection now follows from the verified
free-energy derivative in both the continuous and antiferroelectric
regimes. Its range and upper endpoints therefore hold for every
admissible spectral parameter.
-/

namespace SixVertexJams.Spectral

open Set Filter BoundaryTransform
open scoped Topology

noncomputable section

theorem hasDerivAt_af_boundaryFreeEnergy (P : Parameters) (hr : P.regime = .antiferroelectric)
    {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (boundaryFreeEnergyCandidate P (afHReal P)) (secantMeanAtTilt P lam) lam := by
  simpa only [secantMeanAtTilt, spectralMoment, pow_zero, one_mul, secantPayoff] using
    hasDerivAt_boundaryFreeEnergyCandidate_af P hlam hr

theorem af_curveAtTilt_reflection (P : Parameters) (hr : P.regime = .antiferroelectric)
    {lam : ℝ} (hlam : 0 < lam) :
    curveAbscissaAtTilt P (rowFreeEnergy P.weights lam) = 1 - curveHeightAtTilt P lam ∧
      curveHeightAtTilt P (rowFreeEnergy P.weights lam) = 1 - curveAbscissaAtTilt P lam :=
  curveAtTilt_reflection_of_candidate P (afHReal P)
    (fun _ hx => afHReal_pos P hx) (afHReal_reflect P)
    (fun _ hz => hasDerivAt_af_boundaryFreeEnergy P hr hz) hlam

/-- The anti-diagonal relation (3.19) in all three regimes. -/
theorem curveAtTilt_reflection (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    curveAbscissaAtTilt P (rowFreeEnergy P.weights lam) = 1 - curveHeightAtTilt P lam ∧
      curveHeightAtTilt P (rowFreeEnergy P.weights lam) = 1 - curveAbscissaAtTilt P lam := by
  by_cases hr : P.regime = .antiferroelectric
  · exact af_curveAtTilt_reflection P hr hlam
  · exact continuous_curveAtTilt_reflection P hr hlam

theorem curveAtTilt_ranges (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    0 < curveHeightAtTilt P lam ∧
      curveHeightAtTilt P lam < curveAbscissaAtTilt P lam ∧ curveAbscissaAtTilt P lam < 1 :=
  curveAtTilt_ranges_of_reflection P (fun _ hl => curveAtTilt_reflection P hl) hlam

theorem tendsto_curveAbscissaAtTilt_atTop (P : Parameters) :
    Tendsto (curveAbscissaAtTilt P) atTop (𝓝 1) :=
  (tendsto_curveAtTilt_atTop_of_reflection P (fun _ hl => curveAtTilt_reflection P hl)).1

theorem tendsto_curveHeightAtTilt_atTop (P : Parameters) :
    Tendsto (curveHeightAtTilt P) atTop (𝓝 (1 - lowerEndpointAbscissa P)) :=
  (tendsto_curveAtTilt_atTop_of_reflection P (fun _ hl => curveAtTilt_reflection P hl)).2

end

end SixVertexJams.Spectral
