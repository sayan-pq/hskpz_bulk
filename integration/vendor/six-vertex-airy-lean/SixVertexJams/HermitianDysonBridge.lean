import SixVertexJams.HermitianBridgeSnapshot
import SixVertexJams.BridgeKernelUniqueness
import SixVertexJams.BridgeObservationExt
import SixVertexJams.RationalBridgeTimes

/-!
# Continuous Hermitian eigenbridge and the coalescing nonintersecting bridge
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory ProbabilityTheory Brownian

noncomputable section

/-- The all-zero endpoint extension is the law of the increasing eigenvalues
of the pinned Hermitian Brownian bridge, as a law on continuous paths. -/
theorem hermitianBridgeFamilyMeasure_eq_zeroClosedBridgeMeasure (n : ℕ) :
    hermitianBridgeFamilyMeasure n = (zeroClosedBridgeLaw n : Measure (BridgeFamily n)) := by
  let u : ℕ × ℕ → UnitTime := fun q => rationalBridgeTime q.1 q.2
  let D := range u
  haveI : Countable D := (countable_range u).to_subtype
  have hlt (s : D) : (s.val : ℝ) < 1 := by
    obtain ⟨⟨a, b⟩, h⟩ := s.property
    rw [← h]
    exact rationalBridgeTime_lt_one a b
  let K (s t : D) (x : Fin n → ℝ) : ProbabilityMeasure (Fin n → ℝ) :=
    if h : s < t then
      dysonMotionLaw (bridgeOneStepVariance_pos (show s.val < t.val from h) (hlt t))
        (scaleChamberPoint (bridgeOneStepScale s.val t.val) (bridgeOneStepScale_nonneg _ _) (orderedVector x))
    else diracProba x
  apply bridgeFamilyMeasure_eq_of_finset_observations (D := D) denseRange_rationalBridgeTimes
  intro A
  apply finiteBridgeObservations_eq_of_common_transition (K := K)
  · intro t
    obtain ⟨⟨a, b⟩, hab⟩ := t.property
    rw [← hab]
    exact hermitianBridgeFamilyMeasure_map_rationalTime a b
  · intro s t hst
    simp only [K, dif_pos hst]
    exact (continuous_dysonMotionLaw (bridgeOneStepVariance_pos (show s.val < t.val from hst) (hlt t))).comp
      ((continuous_scaleChamberPoint _ _).comp continuous_orderedVector)
  · intro s t hst ψ g _ _
    simp only [K, dif_pos hst]
    exact integral_hermitianBridgeFamily_product_suffix (show s.val < t.val from hst) (hlt t) ψ g
  · intro s t hst ψ g hψ hg
    simp only [K, dif_pos hst]
    obtain ⟨⟨a, b⟩, hab⟩ := s.property
    obtain ⟨⟨c, d⟩, hcd⟩ := t.property
    have hst' : s.val < t.val := hst
    have hR : rationalBridgeTime a b < rationalBridgeTime c d := by
      change u (a, b) < u (c, d)
      rw [hab, hcd]
      exact hst'
    obtain ⟨i, j, hij⟩ := exists_rationalBridgeTime_suffix_div a b c d hR
    have hr : (rationalBridgeTime i j : ℝ) = ((t.val : ℝ) - s.val) / (1 - (s.val : ℝ)) := by
      rw [← hab, ← hcd]
      exact hij
    exact integral_zeroBridge_product_suffix hst' (hlt t) i j hr ψ g hψ hg

theorem hermitianBridgeFamilyLaw_eq_zeroClosedBridgeLaw (n : ℕ) :
    hermitianBridgeFamilyLaw n = zeroClosedBridgeLaw n :=
  Subtype.ext (hermitianBridgeFamilyMeasure_eq_zeroClosedBridgeMeasure n)

end

end SixVertexJams.Dyson
