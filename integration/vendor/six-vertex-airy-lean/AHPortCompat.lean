import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace MeasureTheory.Measure

/-- The older argument form of the probability pushforward fact. -/
theorem isProbabilityMeasure_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω'}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  (isProbabilityMeasure_map_iff hf).2 inferInstance

end MeasureTheory.Measure
