import AggarwalHuang.ProfileDerandomization
import AggarwalHuang.FreeBridgeEnvelope
import SixVertexJams.DysonZeroBridgeDensity

/-!
# Sources measurable from the actual free-bridge path

The standard-Borel source is selected from the auxiliary source--path
law by the proved fixed-seed construction, preserving the entire good
event's failure probability.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble

noncomputable section

theorem exists_freeOrderedBridge_path_measurable_source_good_event {n m : ℕ}
    (Q : ProbabilityMeasure (closedChamber n × Block m))
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hLaw : (Q : Measure (closedChamber n × Block m)).snd=freeOrderedBridgeMeasure x y)
    {G : Set (closedChamber n × Block m)} (hG : MeasurableSet G) :
    ∃ (A : Block m → closedChamber n) (H : Set (Block m)),Measurable A ∧ MeasurableSet H ∧
      (∀ p ∈ H,(A p,p) ∈ G) ∧
      freeOrderedBridgeMeasure x y Hᶜ ≤ (Q : Measure (closedChamber n × Block m)) Gᶜ := by
  letI : PolishSpace (closedChamber n) := (isClosed_monotone : IsClosed (closedChamber n)).polishSpace
  haveI : Nonempty (closedChamber n) := ⟨⟨fun _ => 0,monotone_const⟩⟩
  haveI : IsProbabilityMeasure (freeOrderedBridgeMeasure x y) := freeOrderedBridgeMeasure_isProbability hx hy
  exact exists_measurable_source_good_event (Q : Measure (closedChamber n × Block m))
    (freeOrderedBridgeMeasure x y) hLaw hG

end
end AggarwalHuang
