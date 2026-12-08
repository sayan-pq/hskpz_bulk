import SixVertexJams.HermitianSpectralBridgeTransition
import SixVertexJams.HermitianBridgeGaussianTail

/-!
# Gaussian sup-norm tails under the family-of-paths representation
-/

namespace SixVertexJams.Dyson

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem norm_increasingFamilyOfHermitianEigenPath_le {n : ℕ} (p : HermitianEigenPath n) :
    ‖increasingFamilyOfHermitianEigenPath p‖ ≤ ‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖p t (((finCongr (Fintype.card_fin n)).symm i).rev)‖ ≤ ‖p‖
  exact (norm_le_pi_norm _ _).trans (ContinuousMap.norm_coe_le_norm p t)

/-- The increasing eigenvalue family of the Hermitian bridge has a
Gaussian tail in the uniform path norm. -/
theorem exists_hermitianBridgeFamilyMeasure_gaussianTail (n : ℕ) :
    ∃ C > 0, ∃ c > 0, ∀ R ≥ 0, hermitianBridgeFamilyMeasure n
      {p | R < ‖p‖} ≤ ENNReal.ofReal (C * Real.exp (-c * R ^ 2)) := by
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_hermitianBridgeEigenMeasure_gaussianTail n
  refine ⟨C, hC, c, hc, fun R hR => ?_⟩
  rw [hermitianBridgeFamilyMeasure_eq_map_eigenMeasure,
    Measure.map_apply continuous_increasingFamilyOfHermitianEigenPath.measurable
      (measurableSet_lt measurable_const continuous_norm.measurable)]
  apply le_trans (measure_mono ?_) (hTail R hR)
  intro p hp
  exact (show R < ‖increasingFamilyOfHermitianEigenPath p‖ from hp).trans_le
    (norm_increasingFamilyOfHermitianEigenPath_le p)

end

end SixVertexJams.Dyson
