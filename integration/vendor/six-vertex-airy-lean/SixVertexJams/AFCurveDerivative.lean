import SixVertexJams.AFCurveIntegral
import SixVertexJams.CurveDerivative
import SixVertexJams.AFBoundaryFreeEnergy

/-!
# The boundary free-energy derivative in regime AF

The exact logarithmic derivative of the AF theta product gives the
secant expectation of Lemma 3.11 after the spectral change of variable.
-/

namespace SixVertexJams.Spectral

open Set BoundaryTransform

noncomputable section

theorem hasDerivAt_boundaryFreeEnergyCandidate_af (P : Parameters) {lam : ℝ}
    (hlam : 0 < lam) (hr : P.regime = .antiferroelectric) :
    HasDerivAt (boundaryFreeEnergyCandidate P (afHReal P))
      (spectralExpectation P (fun h => powerSecant (spectralBeta P) (spectralExponential P h))
        (P.inverse lam)) lam := by
  have hx := P.inverse_mem_open hlam
  rw [af_secantExpectation_eq_logDerivative P hx hr, div_eq_mul_inv]
  have h := hasDerivAt_log_growthBase P (afHReal P) hx
    (fun _ hy => afHReal_pos P hy) (fun y _ => (analyticAt_afHReal P y).differentiableAt)
  exact h.comp lam (P.hasDerivAt_inverse hlam)

end

end SixVertexJams.Spectral
