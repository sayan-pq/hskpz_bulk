import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace MeasureTheory

theorem measureReal_univ_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  simp [Measure.real]

end MeasureTheory
