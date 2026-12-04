module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A second-moment lower bound for positive partition functions -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- The Paley–Zygmund inequality at half the mean, in the form used for
a positive Wick partition function. -/
theorem one_div_four_mul_le_measureReal_of_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    (hX₂ : Integrable (fun ω ↦ X ω ^ 2) μ)
    {m C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hmean : (∫ ω, X ω ∂μ) = m) (hBound : (∫ ω, X ω ^ 2 ∂μ) ≤ C * m^2) :
    1 / (4*C) ≤ μ.real {ω | m/2 < X ω} := by
  let A := {ω | m/2 < X ω}
  let J := A.indicator (fun _ : Ω ↦ (1:ℝ))
  have hA : MeasurableSet A := measurableSet_lt measurable_const hX
  have hXlp : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hX₂
  have hX₁ : Integrable X μ := hXlp.integrable (by norm_num)
  have hJm : Measurable J := measurable_const.indicator hA
  have hIntJ : Integrable (fun ω ↦ J ω ^ 2) μ := by
    have he : (fun ω ↦ J ω ^ 2) = J := by
      funext ω
      by_cases h : ω ∈ A <;> simp [J, h]
    rw [he]
    exact (integrable_const (1:ℝ)).indicator hA
  have hJlp : MemLp J 2 μ := (memLp_two_iff_integrable_sq hJm.aestronglyMeasurable).mpr hIntJ
  have hJ₀ : 0 ≤ᵐ[μ] J := ae_of_all _ fun ω ↦
    indicator_nonneg (fun (_ : Ω) _ ↦ (by norm_num : (0:ℝ) ≤ 1)) ω
  have hXJ := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) (f := X) (g := J)
    (by norm_num [Real.holderConjugate_iff]) (ae_of_all _ hX₀)
    hJ₀ (by simpa using hXlp) (by simpa using hJlp)
  have hLeft : (fun ω ↦ X ω * J ω) = A.indicator X := by
    funext ω
    by_cases h : ω ∈ A <;> simp [J,h]
  have hRight : (fun ω ↦ J ω ^ (2:ℝ)) = J := by
    funext ω
    by_cases h : ω ∈ A <;> simp [J,h]
  rw [hLeft, integral_indicator hA, hRight, show (∫ ω, J ω ∂μ) = μ.real A by
    change (∫ ω, A.indicator (fun _ : Ω ↦ (1:ℝ)) ω ∂μ) = _
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one],
    show (1:ℝ)/2 = 2⁻¹ by norm_num] at hXJ
  simp only [Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at hXJ
  have hRest : (∫ ω in Aᶜ, X ω ∂μ) ≤ m/2 := by
    calc
      _ ≤ ∫ _ in Aᶜ, m/2 ∂μ := by
        apply setIntegral_mono_on hX₁.integrableOn (integrable_const _).integrableOn hA.compl
        intro ω hω
        exact le_of_not_gt hω
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
            (by simpa only [ENNReal.ofReal_one, measure_univ] using
              (measure_mono (μ := μ) (subset_univ Aᶜ))))
  have hMass : m/2 ≤ ∫ ω in A, X ω ∂μ := by
    have hh := integral_add_compl hA hX₁
    rw [hmean] at hh
    linarith only [hRest,hh]
  have hm₀ : 0 ≤ μ.real A := measureReal_nonneg
  have hSq : (m/2)^2 ≤ (∫ ω, X ω ^ 2 ∂μ) * μ.real A := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ m/2) (hMass.trans hXJ) 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), Real.sq_sqrt hm₀] at h
  have h := hSq.trans (mul_le_mul_of_nonneg_right hBound hm₀)
  apply (div_le_iff₀ (by positivity : 0 < 4*C)).mpr
  have hm₂ : 0 < m^2 := by positivity
  apply le_of_mul_le_mul_left _ hm₂
  nlinarith only [h]

end HalfSpaceKPZ
