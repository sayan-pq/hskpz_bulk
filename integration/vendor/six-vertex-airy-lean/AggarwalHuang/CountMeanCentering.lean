import AggarwalHuang.ConditionalProfileMean
import Mathlib.Probability.Moments.Basic

/-!
# Centering count concentration at the averaged deterministic profile
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- A bounded count concentrated near a bounded deterministic median
has the expectation bound used in Equation 11.22. -/
theorem abs_mean_sub_bounded_center_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Ω → ℝ} (hHI : Integrable H P) (hHM : Measurable H)
    {n Y a : ℝ} (hH : ∀ ω,H ω ∈ Icc (0:ℝ) n)
    (hY : Y ∈ Icc (0:ℝ) n) (ha : 0 ≤ a) :
    |(∫ ω,H ω ∂P)-Y| ≤ a+n*P.real {ω | a ≤ |H ω-Y|} := by
  let F := {ω | a ≤ |H ω-Y|}
  have hF : MeasurableSet F := measurableSet_le measurable_const ((hHM.sub_const Y).abs)
  have hDiff : Integrable (fun ω => H ω-Y) P := hHI.sub (integrable_const Y)
  have hBound (ω : Ω) : ‖H ω-Y‖ ≤ n := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [(hH ω).1,hY.2],by linarith only [(hH ω).2,hY.1]⟩
  have hBad : |∫ ω in F,H ω-Y ∂P| ≤ n*P.real F := by
    simpa only [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const
      (f := fun ω => H ω-Y) (C := n) (measure_ne_top P F).lt_top (fun ω _ => hBound ω)
  have hGood : |∫ ω in Fᶜ,H ω-Y ∂P| ≤ a*P.real Fᶜ := by
    simpa only [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const
      (f := fun ω => H ω-Y) (C := a) (measure_ne_top P Fᶜ).lt_top (fun ω hω => by
        rw [Real.norm_eq_abs]
        exact (lt_of_not_ge (show ¬a ≤ |H ω-Y| from hω)).le)
  have hSplit := integral_add_compl hF hDiff
  have hEq : (∫ ω,H ω-Y ∂P)=(∫ ω,H ω ∂P)-Y := by
    rw [integral_sub hHI (integrable_const Y)]
    simp only [integral_const,measureReal_univ_eq_one,one_smul]
  have hMass : P.real Fᶜ ≤ 1 := measureReal_le_one
  rw [← hEq,← hSplit]
  exact (abs_add_le _ _).trans ((add_le_add hBad hGood).trans (by
    have h := mul_le_mul_of_nonneg_left hMass ha
    nlinarith only [h]))

/-- The median-centered concentration transfers to an averaged
profile once its tail is close to the actual expected count. -/
theorem count_profile_failure_le_median_failure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Ω → ℝ} (hHI : Integrable H P) (hHM : Measurable H)
    {n Y a η E A : ℝ} (hn : 0 ≤ n) (hH : ∀ ω,H ω ∈ Icc (0:ℝ) n)
    (hY : Y ∈ Icc (0:ℝ) n) (ha : 0 ≤ a)
    (hTail : P.real {ω | a ≤ |H ω-Y|} ≤ η)
    (hMean : |(∫ ω,H ω ∂P)-A| ≤ E) :
    P.real {ω | 2*a+n*η+E ≤ |H ω-A|} ≤ P.real {ω | a ≤ |H ω-Y|} := by
  have hCenter : |Y-A| ≤ a+n*η+E := by
    have h := (abs_mean_sub_bounded_center_le P hHI hHM hH hY ha).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hTail hn) a)
    have hEq : Y-A= -((∫ ω,H ω ∂P)-Y)+((∫ ω,H ω ∂P)-A) := by ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    simpa only [abs_neg,add_assoc] using add_le_add h hMean
  apply measureReal_mono _ (measure_ne_top P _)
  intro ω hω
  by_contra! hNot
  change 2*a+n*η+E ≤ |H ω-A| at hω
  change ¬a ≤ |H ω-Y| at hNot
  have hLt := lt_of_not_ge hNot
  have hTriangle : |H ω-A| ≤ |H ω-Y|+|Y-A| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (H ω-Y) (Y-A)
  linarith only [hω,hLt,hCenter,hTriangle]

end
end AggarwalHuang
