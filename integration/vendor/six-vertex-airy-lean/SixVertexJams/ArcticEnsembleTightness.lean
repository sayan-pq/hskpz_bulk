import SixVertexJams.ArcticClosedBrownianReduction
import SixVertexJams.BridgeWholePathTightness

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe LineEnsemble MeasureTheory Dyson
open scoped Topology

noncomputable section

theorem closedFreeBrownianExtension (m : ℕ) : ClosedFreeBrownianExtension m :=
  closedFreeBrownianExtension_of_ascending m
    nonintersectingUnitBridgeLaw_exists_orderedCoupling
    (fun _ _ _ _ hx hy => isTight_nonintersectingUnitBridgeLaw_of_tendsto_closed hx hy)

theorem standardFreeBridgeLimit (P : Parameters) (m : ℕ) : StandardFreeBridgeLimit P m :=
  standardFreeBridgeLimit_of_closedExtension P m (closedFreeBrownianExtension m)

/-- The full arctic ensemble is tight for every sequence of positive tilts
in a compact interval, as in Proposition 6.5. -/
theorem arcticEnsembleLaw_isTight_compact_tilts (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hRange : u₀ ≤ u₁) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Icc u₀ u₁) :
    IsTightMeasureSet (range fun i => (arcticEnsembleLaw P (N i) (u i) : Measure Ensemble)) :=
  isTight_arcticEnsembleLaw_compact_tilts_of_free P hu₀ hRange hN hu (standardFreeBridgeLimit P)

theorem arcticEnsembleLaw_isTight_of_tilt_tendsto (P : Parameters) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {v : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v)) :
    IsTightMeasureSet (range fun i => (arcticEnsembleLaw P (N i) (u i) : Measure Ensemble)) :=
  isTight_arcticEnsembleLaw_of_standardFreeBridgeLimit P hN hu hv hU (standardFreeBridgeLimit P)

/-- Every weak limit in Proposition 6.5 is strictly ordered and satisfies
the Brownian Gibbs property with diffusion coefficient two. -/
theorem arcticEnsembleLimit_ordered_Gibbs_compact_tilts (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Icc u₀ u₁)
    {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun i => arcticEnsembleLaw P (N i) (u i)) atTop (𝓝 μ)) :
    (∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L) ∧ HasBrownianGibbs 2 (μ : Measure Ensemble) :=
  arcticEnsembleLimit_ordered_Gibbs_compact_tilts_of_free P hu₀ hN hu (standardFreeBridgeLimit P) hμ

theorem arcticEnsembleLimit_ordered_Gibbs_of_tilt_tendsto (P : Parameters) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {v : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v))
    {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun i => arcticEnsembleLaw P (N i) (u i)) atTop (𝓝 μ)) :
    (∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L) ∧ HasBrownianGibbs 2 (μ : Measure Ensemble) :=
  arcticEnsembleLimit_ordered_Gibbs_of_standardFreeBridgeLimit P hN hu hv hU (standardFreeBridgeLimit P) hμ

end

end SixVertexJams.WindowLowerTail
