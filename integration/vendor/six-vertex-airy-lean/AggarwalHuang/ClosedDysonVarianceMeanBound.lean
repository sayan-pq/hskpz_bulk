import AggarwalHuang.DysonCountWeakContinuity
import AggarwalHuang.DeformedDysonVarianceMeanBound

/-!
# Either mean bounds the actual Dyson count variance at closed sources

The finite-compression spectral estimate extends through the actual
transition law to configurations with repeated starting coordinates.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem closedDysonCountVariance_le_min_mean {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s : ℝ) :
    closedDysonCountVariance t x s ≤
      min (closedDysonCountMean t x s) ((n:ℝ)-closedDysonCountMean t x s) := by
  let X (j : ℕ) : closedChamber n :=
    ⟨(strictBridgeEndpointApprox x j).val,(strictBridgeEndpointApprox x j).property.monotone⟩
  have hX : Tendsto X atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr (tendsto_strictBridgeEndpointApprox x)
  have hMean := tendsto_closedDysonCountMean ht X hX s
  apply le_of_tendsto_of_tendsto (tendsto_closedDysonCountVariance ht X hX s)
    (hMean.min (hMean.const_sub (n:ℝ)))
  apply Eventually.of_forall
  intro j
  exact variance_gueCountAbove_deformed_le_min_mean hn ht (strictBridgeEndpointApprox x j) s

theorem closedDysonCountVariance_le_mean {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s : ℝ) :
    closedDysonCountVariance t x s ≤ closedDysonCountMean t x s :=
  (closedDysonCountVariance_le_min_mean hn ht x s).trans (min_le_left _ _)

theorem closedDysonCountVariance_le_complement_mean {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : closedChamber n) (s : ℝ) :
    closedDysonCountVariance t x s ≤ (n:ℝ)-closedDysonCountMean t x s :=
  (closedDysonCountVariance_le_min_mean hn ht x s).trans (min_le_right _ _)

end
end AggarwalHuang
