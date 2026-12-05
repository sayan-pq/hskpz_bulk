module

public import HalfSpaceKPZ.Polymer.AiryParabolicTopLinePathLaw
public import HalfSpaceKPZ.Polymer.OUPhysicalFourthMoment

/-! # Continuous stationary and parabolic Airy top-line laws -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- The exact Airy top-line finite laws have a quartic increment bound. -/
theorem airyTopLineFourthMomentBound_proved : AiryTopLineFourthMomentBound :=
  airyTopLineFourthMomentBound_of_shortOUChain (2056*ouLocalMomentConstant)
    (mul_nonneg (by norm_num) ouLocalMomentConstant_nonneg)
    (fun n r _ ↦ noncollidingOUChain_maximum_fourthMoment n r)

/-- The exact stationary Airy top-line process has a unique continuous
path law. -/
theorem existsUnique_airyTopLinePathLaw :
    ∃! μ : Measure C(ℝ,ℝ), IsProbabilityMeasure μ ∧
      μ.map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = airyTopLineProcessLaw :=
  existsUnique_airyTopLinePathLaw_of_fourthMomentBound airyTopLineFourthMomentBound_proved

/-- With the parabolic correction in the manuscript's normalization, the
top-line finite laws also determine a unique continuous path law. -/
theorem existsUnique_parabolicAiryTopLinePathLaw :
    ∃! μ : Measure C(ℝ,ℝ), IsProbabilityMeasure μ ∧
      μ.map (fun f : C(ℝ,ℝ) ↦ (⇑f : ℝ → ℝ)) = parabolicAiryTopLineProcessLaw :=
  existsUnique_parabolicAiryTopLinePathLaw_of_fourthMomentBound airyTopLineFourthMomentBound_proved

end HalfSpaceKPZ.Polymer
