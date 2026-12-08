import SixVertexJams.GeometricMeshLower
import SixVertexJams.GeometricCriticalTight
import SixVertexJams.AiryBrownianRainsTransfer

/-! # Tightness and Rains moment transfer from one-time bulk limits -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- The genuine probability-valued critical sampler agrees with the exact
boundary parameter throughout the asymptotic regime. -/
theorem eventually_criticalDiagonalHeightLaw_eq_measure
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (rL rR : ℝ) :
    ∀ᶠ n in atTop, (criticalDiagonalHeightLaw q hq hq₁ rL rR n : Measure ℝ) =
      diagonalHeightMeasure q n (criticalBoundaryHeightParam q rL n) (criticalBoundaryHeightParam q rR n) := by
  filter_upwards [eventually_geometricBoundaryTilt_exact hq hq₁ rL,
    eventually_geometricBoundaryTilt_exact hq hq₁ rR] with n hl hr
  change diagonalHeightMeasure q n (Real.exp (-geometricBoundaryTilt q rL n))
    (Real.exp (-geometricBoundaryTilt q rR n)) = _
  rw [hl, hr]
  rfl

theorem criticalDiagonalHeightLaw_isTight_of_oneTimeBulkExitLimit
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {hd : ENNReal.ofReal q * ENNReal.ofReal q < 1}
    (hWeak : HasOneTimeBulkExitLimit q hd) (rL rR : ℝ) :
    IsTightMeasureSet (range fun n => (criticalDiagonalHeightLaw q hq hq₁ rL rR n : Measure ℝ)) := by
  apply criticalDiagonalHeightLaw_isTight geometricWalkWeights rfl hq hq₁ rL rR
    (criticalDiagonalHeightLaw q hq hq₁ rL rR)
    (eventually_criticalDiagonalHeightLaw_eq_measure hq hq₁ rL rR)
  intro p hp
  obtain ⟨A, _, hA⟩ := exists_eventually_lowerContinuation_at_blockWidth hq hq₁ hWeak hp
  exact ⟨A,hA⟩

theorem criticalDiagonalHeightLaw_tilted_upper_of_oneTimeBulkExitLimit
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {hd : ENNReal.ofReal q * ENNReal.ofReal q < 1}
    (hWeak : HasOneTimeBulkExitLimit q hd) (r : ℝ) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop,
      (criticalDiagonalHeightLaw q hq hq₁ 0 r n : Measure ℝ) (Ioi R) ≤ ε := by
  obtain ⟨A, _, hA⟩ := exists_eventually_lowerContinuation_at_blockWidth hq hq₁ hWeak
    (show (1/2 : ℝ≥0∞) < 1 by norm_num)
  intro ε hε
  obtain ⟨R, hR⟩ := rainsTiltedHeightMeasure_upper_tight geometricWalkWeights rfl
    hq hq₁ r A hA ε hε
  refine ⟨R, ?_⟩
  filter_upwards [hR, eventually_criticalDiagonalHeightLaw_tilted hq hq₁ r] with n hn hm
  rwa [hm]

end

end SixVertexJams.GeometricLPP
