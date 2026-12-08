import SixVertexJams.HermitianSpectralBridgeTransition

/-!
# The two order conventions for the Hermitian eigenvalue paths
-/

namespace SixVertexJams.Dyson

open MeasureTheory Brownian

noncomputable section

/-- Package the increasingly indexed paths as a single vector path in
the decreasing eigenvalue order of the manuscript. -/
def bridgeFamilyToDescendingEigenPath {n : ℕ} (p : BridgeFamily n) : HermitianEigenPath n :=
  ⟨fun t i => p (finCongr (Fintype.card_fin n) i.rev) t,
    continuous_pi fun i => (p (finCongr (Fintype.card_fin n) i.rev)).continuous⟩

theorem continuous_bridgeFamilyToDescendingEigenPath {n : ℕ} :
    Continuous (@bridgeFamilyToDescendingEigenPath n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun i => continuous_eval.comp
    (((continuous_apply (finCongr (Fintype.card_fin n) i.rev)).comp continuous_fst).prodMk continuous_snd)

theorem bridgeFamilyToDescendingEigenPath_hermitianBridgeFamilySample {n : ℕ}
    (f : HermitianBridgeDrivers n) :
    bridgeFamilyToDescendingEigenPath (hermitianBridgeFamilySample f) = hermitianBridgeEigenPath f := by
  apply ContinuousMap.ext
  intro t
  have hv := observeBridgeFamily_hermitianBridgeFamilySample f t
  ext i
  change observeBridgeFamily t (hermitianBridgeFamilySample f) (finCongr (Fintype.card_fin n) i.rev) =
    sortedEigenvalues (hermitianBridgeAt f t) i
  rw [hv, finiteIncreasingEigenvalues, Equiv.symm_apply_apply]
  simp [increasingEigenvalues]

theorem hermitianBridgeFamilyMeasure_map_descending (n : ℕ) :
    (hermitianBridgeFamilyMeasure n).map bridgeFamilyToDescendingEigenPath = hermitianBridgeEigenMeasure n := by
  unfold hermitianBridgeFamilyMeasure hermitianBridgeEigenMeasure
  rw [Measure.map_map continuous_bridgeFamilyToDescendingEigenPath.measurable
    continuous_hermitianBridgeFamilySample.measurable]
  congr 1
  funext f
  exact bridgeFamilyToDescendingEigenPath_hermitianBridgeFamilySample f

end

end SixVertexJams.Dyson
