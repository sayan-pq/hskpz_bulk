import SixVertexJams.ProbeStepConcentration
import SixVertexJams.Coupling

/-!
# The finite domain-wall law as a probability measure
-/

namespace SixVertexJams.Configuration

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

instance (N : ℕ) : MeasurableSpace (Configuration N) := ⊤

instance (N : ℕ) : DiscreteMeasurableSpace (Configuration N) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The probability mass function whose weights are the exact vertex weights. -/
def probabilityPMF (W : Weights) (N : ℕ) : PMF (Configuration N) :=
  PMF.ofFintype (fun σ => ENNReal.ofReal (σ.probability W)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => (σ.probability_pos W).le),
      sum_probability, ENNReal.ofReal_one])

def probabilityMeasure (W : Weights) (N : ℕ) : Measure (Configuration N) :=
  (probabilityPMF W N).toMeasure

instance probabilityMeasure_isProbability (W : Weights) (N : ℕ) :
    IsProbabilityMeasure (probabilityMeasure W N) := by
  unfold probabilityMeasure
  infer_instance

theorem probabilityMeasure_singleton (W : Weights) {N : ℕ} (σ : Configuration N) :
    probabilityMeasure W N {σ} = ENNReal.ofReal (σ.probability W) := by
  rw [probabilityMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

open Classical in
theorem probabilityMeasure_real_eq_sum (W : Weights) {N : ℕ} (A : Set (Configuration N)) :
    (probabilityMeasure W N).real A = ∑ σ : Configuration N, if σ ∈ A then σ.probability W else 0 := by
  classical
  rw [Measure.real, probabilityMeasure, PMF.toMeasure_apply_fintype _ A, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro σ _
    by_cases h : σ ∈ A
    · simp [h, probabilityPMF, (σ.probability_pos W).le]
    · simp [h]
  · intro σ _
    by_cases h : σ ∈ A <;> simp [h, probabilityPMF]

end

end SixVertexJams.Configuration
