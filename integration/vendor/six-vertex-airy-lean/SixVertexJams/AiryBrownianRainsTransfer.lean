import SixVertexJams.AiryBrownianVariationalLaw
import SixVertexJams.GeometricRainsLimitTransfer
import SixVertexJams.GeometricLPPBoundaryLimit

/-!
# Applying the finite Rains identity to the Airy–Brownian limit
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory Probe Brownian LineEnsemble
open scoped ENNReal Topology

noncomputable section

def criticalDiagonalHeightLaw (q : ℝ) (hq : 0 < q) (h₁ : q < 1) (rL rR : ℝ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  let p := Real.exp (-geometricBoundaryTilt q rL n)
  let v := Real.exp (-geometricBoundaryTilt q rR n)
  have hp : ENNReal.ofReal p < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (geometricBoundaryTilt_pos hq h₁ rL n)))
  have hv : ENNReal.ofReal v < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (geometricBoundaryTilt_pos hq h₁ rR n)))
  have hQ : ENNReal.ofReal q < 1 := ENNReal.ofReal_lt_one.mpr h₁
  have hd : ENNReal.ofReal q * ENNReal.ofReal q < 1 :=
    (mul_le_of_le_one_right' hQ.le).trans_lt hQ
  haveI := isProbabilityMeasure_rectangleLaw n n (ENNReal.ofReal p) (ENNReal.ofReal v)
    (ENNReal.ofReal q * ENNReal.ofReal q) hp hv hd
  ⟨diagonalHeightMeasure q n p v, Measure.isProbabilityMeasure_map
    (measurable_of_countable (centeredDiagonalHeight q n ∘ lastPassage n n)).aemeasurable⟩

theorem eventually_criticalDiagonalHeightLaw_original {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ) :
    ∀ᶠ n in atTop, (criticalDiagonalHeightLaw q hq h₁ (-r) 0 n : Measure ℝ) =
      diagonalHeightMeasure q n (q * Real.exp (-rainsCriticalTilt q r n)) q := by
  filter_upwards [eventually_geometricBoundaryTilt_exact hq h₁ (-r),
    eventually_geometricBoundaryTilt_exact hq h₁ 0] with n hL hR
  change diagonalHeightMeasure q n (Real.exp (-geometricBoundaryTilt q (-r) n))
    (Real.exp (-geometricBoundaryTilt q 0 n)) = _
  rw [hL, hR]
  simp only [geometricEdgeTilt, rainsCriticalTilt, neg_div, neg_mul, zero_div, zero_mul, Real.exp_zero, mul_one]

theorem eventually_criticalDiagonalHeightLaw_tilted {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (r : ℝ) :
    ∀ᶠ n in atTop, (criticalDiagonalHeightLaw q hq h₁ 0 r n : Measure ℝ) =
      diagonalHeightMeasure q n q (q * Real.exp (rainsCriticalTilt q r n)) := by
  filter_upwards [eventually_geometricBoundaryTilt_exact hq h₁ 0,
    eventually_geometricBoundaryTilt_exact hq h₁ r] with n hL hR
  change diagonalHeightMeasure q n (Real.exp (-geometricBoundaryTilt q 0 n))
    (Real.exp (-geometricBoundaryTilt q r n)) = _
  rw [hL, hR]
  simp only [geometricEdgeTilt, rainsCriticalTilt, zero_div, zero_mul, Real.exp_zero, mul_one]

/-- The geometric variational limit and tightness of the exact tilted
law give the manuscript's identity with the finite Rains normalization. -/
theorem lintegral_stationaryAiryProbe_eq_one_of_geometric_limits
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q r : ℝ} (hq : 0 < q) (h₁ : q < 1) (hr : 0 < r)
    (hWeak : Tendsto (criticalDiagonalHeightLaw q hq h₁ (-r) 0) atTop (𝓝 (Airy.brownianVariationalLaw A r)))
    (hUpper : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ,
      ∀ᶠ n in atTop, (criticalDiagonalHeightLaw q hq h₁ 0 r n : Measure ℝ) (Ioi R) ≤ ε) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
      ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) = 1 := by
  have h := lintegral_exp_eq_rains_limit hq h₁ hr hWeak
    (eventually_criticalDiagonalHeightLaw_original hq h₁ r)
    (eventually_criticalDiagonalHeightLaw_tilted hq h₁ r) hUpper
  rw [Airy.lintegral_continuumProbe_eq_variational_moment hA hr, h,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  rw [show -(r ^ 3) / 3 + r ^ 3 / 3 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]

end

end SixVertexJams.GeometricLPP
