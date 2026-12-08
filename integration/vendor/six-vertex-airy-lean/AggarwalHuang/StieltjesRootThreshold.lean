import AggarwalHuang.StieltjesVerticalContinuity

/-!
# Positive threshold tests for the Stieltjes vertical root
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Above every positive test height, the root is detected by the
strict comparison of the height integral with its prescribed mass. -/
theorem lt_stieltjesVerticalRoot_iff
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {c E v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    v < stieltjesVerticalRoot μ c E ↔ c < stieltjesHeightIntegral μ E v := by
  constructor
  · intro h
    have hRoot : 0 < stieltjesVerticalRoot μ c E := hv.trans h
    have hAnti := strictAntiOn_stieltjesHeightIntegral μ hμ E hv hRoot h
    change stieltjesHeightIntegral μ E (stieltjesVerticalRoot μ c E) < _ at hAnti
    rw [stieltjesHeightIntegral_verticalRoot_eq hRoot] at hAnti
    exact hAnti
  · exact stieltjesVerticalRoot_gt_of_height_gt hμ hc hv

/-- Below every positive test height, the root is detected by the
opposite strict comparison of the height integral. -/
theorem stieltjesVerticalRoot_lt_iff
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {c E v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    stieltjesVerticalRoot μ c E < v ↔ stieltjesHeightIntegral μ E v < c := by
  constructor
  · intro h
    by_contra! hMass
    rcases hMass.eq_or_lt with hEq | hLt
    · have hRootEq := stieltjesVerticalRoot_eq_of_witness hμ hv hEq.symm
      exact (ne_of_lt h) hRootEq
    · exact (not_lt_of_ge ((lt_stieltjesVerticalRoot_iff hμ hc hv).mpr hLt).le) h
  · exact stieltjesVerticalRoot_lt_of_height_lt hμ hv

end
end AggarwalHuang
