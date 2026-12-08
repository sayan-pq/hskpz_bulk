import SixVertexJams.HermitianDysonBridge
import SixVertexJams.HermitianBridgePathOrder

/-!
# The zero-endpoint assertion of Lemma 6.2 in decreasing rank order
-/

namespace SixVertexJams.Dyson

open MeasureTheory Brownian

noncomputable section

/-- In the manuscript's decreasing rank convention, the zero-endpoint
nonintersecting bridge is exactly the ordered Hermitian eigenvalue path. -/
theorem closedNonintersectingUnitBridgeLaw_zero_map_descending (n : ℕ) :
    (closedNonintersectingUnitBridgeLaw (zeroChamberPoint n) (zeroChamberPoint n) :
      Measure (BridgeFamily n)).map bridgeFamilyToDescendingEigenPath =
    hermitianBridgeEigenMeasure n := by
  change (zeroClosedBridgeLaw n : Measure (BridgeFamily n)).map bridgeFamilyToDescendingEigenPath = _
  rw [← hermitianBridgeFamilyMeasure_eq_zeroClosedBridgeMeasure, hermitianBridgeFamilyMeasure_map_descending]

end

end SixVertexJams.Dyson
