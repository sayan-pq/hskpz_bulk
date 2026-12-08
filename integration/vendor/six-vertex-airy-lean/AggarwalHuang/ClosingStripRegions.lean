import AggarwalHuang.DysonCombinedCrossMeasurable

/-! # Measurable thin closing-strip regions with the genuine exterior cuts retained -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def leftClosingStrip (L X cR cL : ℝ) : Set ℂ :=
  {z | -X ≤ z.re ∧ z.re ≤ -L ∧ z.re ≤ cR ∧ cL < z.re ∧ |z.im| ≤ 1}

def rightClosingStrip (L X cR cL : ℝ) : Set ℂ :=
  {z | L ≤ z.re ∧ z.re ≤ X ∧ z.re ≤ cR ∧ cL < z.re ∧ |z.im| ≤ 1}

theorem measurableSet_leftClosingStrip (L X cR cL : ℝ) : MeasurableSet (leftClosingStrip L X cR cL) :=
  (measurableSet_le measurable_const Complex.measurable_re).inter
    ((measurableSet_le Complex.measurable_re measurable_const).inter
      ((measurableSet_le Complex.measurable_re measurable_const).inter
        ((measurableSet_lt measurable_const Complex.measurable_re).inter
          (measurableSet_le Complex.measurable_im.abs measurable_const))))

theorem measurableSet_rightClosingStrip (L X cR cL : ℝ) : MeasurableSet (rightClosingStrip L X cR cL) :=
  (measurableSet_le measurable_const Complex.measurable_re).inter
    ((measurableSet_le Complex.measurable_re measurable_const).inter
      ((measurableSet_le Complex.measurable_re measurable_const).inter
        ((measurableSet_lt measurable_const Complex.measurable_re).inter
          (measurableSet_le Complex.measurable_im.abs measurable_const))))

theorem leftClosingStrip_abs_re_le {L X cR cL : ℝ} (hL : 0 ≤ L) (hX : 0 ≤ X)
    {z : ℂ} (hz : z ∈ leftClosingStrip L X cR cL) : |z.re| ≤ X := by
  exact abs_le.mpr ⟨hz.1,by linarith only [hz.2.1,hL,hX]⟩

theorem rightClosingStrip_abs_re_le {L X cR cL : ℝ} (hL : 0 ≤ L)
    {z : ℂ} (hz : z ∈ rightClosingStrip L X cR cL) : |z.re| ≤ X := by
  rw [abs_of_nonneg (hL.trans hz.1)]
  exact hz.2.1

end
end AggarwalHuang
