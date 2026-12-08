import SixVertexJams.ArcticAiryLimit
import SixVertexJams.ArcticCornerLargeDeviation
import SixVertexJams.CornerTails
import SixVertexJams.WeightNormalization

/-!
# Results for the December 6 six-vertex manuscript

Square size is `n + 1`. The curve with Lean index zero is the manuscript's
curve with index one. Equation (1.12) uses the original configuration law,
clamps the uncentered positional path at both ends, and pads absent ranks
by the zero path after centering.
-/

namespace SixVertexJams

open Set Filter MeasureTheory Spectral LineEnsemble
open scoped Topology

/-- Theorem 1.2 for a raw positive weight triple satisfying (1.1).
One spectral normalization works for every corner, size, and tilt.
The finite-law equality identifies the measure used in the limit as
the pushforward of the original weighted domain-wall law. -/
theorem exists_paperEnsembleLimit_of_admissible (W : Weights) (hW : W.admissible) :
    ∃ P : Parameters, (∃ t : ℝ, ∃ ht : 0 < t, W = P.weights.scale t ht) ∧
      (∀ (corner : ArcticCorner) (n : ℕ) (u : ℝ),
        (corner.paperEnsembleLaw P n u : Measure Ensemble) =
          (Configuration.probabilityMeasure W (n + 1)).map
            (fun σ => paperArcticEnsemble (corner.parameters P) (corner.reflection (n + 1) σ) u)) ∧
      ∀ (corner : ArcticCorner) (I : Set ℝ) (u : ℕ → ℝ), IsCompact I → I ⊆ Ioi 0 →
        (∀ n, u n ∈ I) → Tendsto (fun n => corner.paperEnsembleLaw P n (u n)) atTop
          (𝓝 (Airy.stationaryAiryLaw.map measurable_parabolicAiry.aemeasurable)) := by
  obtain ⟨P, t, ht, hWscale, hLaw⟩ := exists_parameters_probabilityMeasure_eq W hW
  refine ⟨P, ⟨t, ht, hWscale⟩, ?_, ?_⟩
  · intro corner n u
    rw [hLaw]
    exact corner.paperEnsembleLaw_eq_map_configuration P n u
  · intro corner I u hI hPos hu
    exact corner.tendsto_paperEnsembleLaw P u hI hPos hu

namespace ArcticCorner

open Probe WindowLowerTail

/-- Equations (1.13) and (1.14) together for one-based integer thresholds
and rows at any corner. A value `i : Fin (n+1)` encodes the index `i.val+1`. -/
theorem tendsto_integerRow_logTail_tangentIntegral (corner : ArcticCorner) (P : Parameters)
    {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain (corner.parameters P))
    (s r : (n : ℕ) → Fin (n + 1))
    (hx : Tendsto (fun n => (((r n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 z.1))
    (hy : Tendsto (fun n => (((s n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 z.2)) :
    Tendsto (fun n => Real.log (probabilityOnConfigurations P.weights
      (fun σ : Configuration (n + 1) => ((r n).val : ℝ) + 1 ≤
        (outerPosition (corner.reflection (n + 1) σ) ((s n).val + 1) : ℝ))) / (n + 1 : ℝ))
      atTop (𝓝 (-(∫ u in leftTangentTilt (corner.parameters P) z..rightTangentTilt (corner.parameters P) z,
        z.1 - tangentAtTilt (corner.parameters P) z.2 u))) := by
  rw [← arcticRate_eq_tangentArea (corner.parameters P) hz]
  exact corner.tendsto_fixedRowLogTail_arcticRate P hz s (fun n => ((r n).val : ℝ) + 1) hx hy

/-- At finite size the normalized row law for the corner parameters is the
law of the reflected observable under the original configuration weights. -/
theorem normalizedRowLaw_eq_map_configuration (corner : ArcticCorner) (P : Parameters)
    (n : ℕ) (u : ℝ) (s : ℕ) :
    (normalizedArcticRowLaw (corner.parameters P) n u s : Measure ℝ) =
      (Configuration.probabilityMeasure P.weights (n + 1)).map
        (fun σ => normalizedArcticRow (corner.parameters P) (corner.reflection (n + 1) σ) u s) := by
  let F := fun σ : Configuration (n + 1) => normalizedArcticRow (corner.parameters P) σ u s
  change (Configuration.probabilityMeasure (corner.parameters P).weights (n + 1)).map F =
    (Configuration.probabilityMeasure P.weights (n + 1)).map (F ∘ corner.reflection (n + 1))
  rw [← Measure.map_map (measurable_of_countable F) (measurable_of_countable _),
    corner.probabilityMeasure_reflection P]

/-- Corollary 1.3 in any corner. The preceding equality identifies the
finite-size random variable under the original law. -/
theorem tendsto_normalizedRowLaw_tracyWidom (corner : ArcticCorner) (P : Parameters) (s : ℕ → ℕ)
    {I : Set ℝ} (hI : IsCompact I) (hArc : I ⊆ arcticHeightRange (corner.parameters P))
    (hRows : ∀ᶠ n in atTop, (s n : ℝ) / (n + 1 : ℝ) ∈ I) :
    Tendsto (fun n => normalizedArcticRowLaw (corner.parameters P) n
      (curveTiltAtHeight (corner.parameters P) ((s n : ℝ) / (n + 1 : ℝ))) (s n))
      atTop (𝓝 tracyWidomGUELaw) :=
  tendsto_normalizedArcticRowLaw_tracyWidom (corner.parameters P) s hI hArc hRows

end ArcticCorner

end SixVertexJams
