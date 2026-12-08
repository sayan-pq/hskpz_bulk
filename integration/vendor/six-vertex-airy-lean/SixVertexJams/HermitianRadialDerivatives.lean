import SixVertexJams.HermitianRankTwo
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiating a smooth spectral function in an off-diagonal direction
-/

namespace SixVertexJams.Dyson

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Curve of candidate eigenvalues under a single normalized off-diagonal
coordinate. The direction is one coordinate increasing and one decreasing. -/
def offDiagonalRootCurve (x step : E) (d h : ℝ) : E :=
  x + (normalizedTwoBlockRadius d h - d / 2) • step

theorem offDiagonalRootCurve_zero (x step : E) {d : ℝ} (hd : 0 < d) :
    offDiagonalRootCurve x step d 0 = x := by
  simp [offDiagonalRootCurve, normalizedTwoBlockRadius_zero hd]

theorem hasDerivAt_offDiagonalRootCurve (x step : E) {d : ℝ} (hd : 0 < d) (h : ℝ) :
    HasDerivAt (offDiagonalRootCurve x step d)
      ((h / (2 * normalizedTwoBlockRadius d h)) • step) h := by
  have hh : HasDerivAt (fun u => normalizedTwoBlockRadius d u - d / 2)
      (h / (2 * normalizedTwoBlockRadius d h)) h :=
    (hasDerivAt_normalizedTwoBlockRadius hd h).sub_const _
  exact (hh.smul_const step).const_add x

theorem hasDerivAt_deriv_offDiagonalRootCurve_zero (x step : E) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (deriv (offDiagonalRootCurve x step d)) (d⁻¹ • step) 0 := by
  have hC : deriv (offDiagonalRootCurve x step d) =
      fun h => (deriv (normalizedTwoBlockRadius d) h) • step := by
    funext h
    rw [(hasDerivAt_offDiagonalRootCurve x step hd h).deriv,
      (hasDerivAt_normalizedTwoBlockRadius hd h).deriv]
  rw [hC]
  exact (hasDerivAt_deriv_normalizedTwoBlockRadius_zero hd).smul_const step

/-- The second derivative in either normalized off-diagonal matrix coordinate
is the difference of the two eigenvalue partials divided by the original gap. -/
theorem hasDerivAt_deriv_comp_offDiagonalRootCurve_zero (f : E → ℝ)
    (hf : ContDiff ℝ 2 f) (x step : E) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (deriv (f ∘ offDiagonalRootCurve x step d))
      (fderiv ℝ f x (d⁻¹ • step)) 0 := by
  let V := offDiagonalRootCurve x step d
  have hF := contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) f from hf)
  have hV (h : ℝ) : HasDerivAt V (deriv V h) h :=
    (hasDerivAt_offDiagonalRootCurve x step hd h).deriv ▸ hasDerivAt_offDiagonalRootCurve x step hd h
  have hP : deriv (f ∘ V) = fun h => fderiv ℝ f (V h) (deriv V h) := by
    funext h
    exact ((hF.1 (V h)).hasFDerivAt.comp_hasDerivAt h (hV h)).deriv
  have hFD : Differentiable ℝ (fderiv ℝ f) := hF.2.2.differentiable (by norm_num)
  have hD := ((hFD (V 0)).hasFDerivAt.comp_hasDerivAt 0 (hV 0)).clm_apply
    (hasDerivAt_deriv_offDiagonalRootCurve_zero x step hd)
  have h0 : V 0 = x := offDiagonalRootCurve_zero x step hd
  have h0' : deriv (offDiagonalRootCurve x step d) 0 = 0 := by
    rw [(hasDerivAt_offDiagonalRootCurve x step hd 0).deriv, zero_div, zero_smul]
  rw [hP]
  simpa only [Function.comp_apply, h0, h0', ContinuousLinearMap.map_zero,
    ContinuousLinearMap.zero_apply, zero_add] using hD

end

end SixVertexJams.Dyson
