import SixVertexJams.Spectral
import SixVertexJams.ConfigurationMeasure

namespace SixVertexJams

open MeasureTheory

/-- A common positive factor in the three vertex weights cancels from the
domain-wall probability measure at every square size. -/
theorem Configuration.probabilityMeasure_scale (W : Weights) (t : ℝ) (ht : 0 < t) (N : ℕ) :
    Configuration.probabilityMeasure (W.scale t ht) N = Configuration.probabilityMeasure W N := by
  apply Measure.ext_of_singleton
  intro σ
  rw [Configuration.probabilityMeasure_singleton, Configuration.probabilityMeasure_singleton,
    Configuration.probability_scale]

/-- Every triple in (1.1) has a spectral representative with exactly the
same probability measure on each finite configuration space. -/
theorem Spectral.exists_parameters_probabilityMeasure_eq (W : Weights) (hW : W.admissible) :
    ∃ P : Spectral.Parameters, ∃ t : ℝ, ∃ ht : 0 < t,
      W = P.weights.scale t ht ∧
      ∀ N : ℕ, Configuration.probabilityMeasure W N = Configuration.probabilityMeasure P.weights N := by
  obtain ⟨P, t, ht, ha, hb, hc⟩ := Spectral.exists_parameters W hW
  have he : W = P.weights.scale t ht := by
    cases W
    congr 1
  exact ⟨P, t, ht, he, fun N => he ▸ Configuration.probabilityMeasure_scale P.weights t ht N⟩

end SixVertexJams
