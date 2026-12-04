module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fourth-moment probability bound for real Gaussian increments -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

/-- The fourth absolute moment of the standard real Gaussian. -/
noncomputable def gaussianFourthMoment : ℝ := ∫ x, |x| ^ 4 ∂gaussianReal 0 1

theorem gaussianFourthMoment_nonneg : 0 ≤ gaussianFourthMoment :=
  integral_nonneg fun _ ↦ by positivity

private theorem lintegral_standardGaussian_pow_four :
    (∫⁻ x, ENNReal.ofReal (|x| ^ 4) ∂gaussianReal 0 1) = ENNReal.ofReal gaussianFourthMoment := by
  have h : MemLp (id : ℝ → ℝ) (4 : ℝ≥0∞) (gaussianReal 0 1) :=
    IsGaussian.memLp_id _ _ (by simp)
  have hi : Integrable (fun x : ℝ ↦ |x| ^ 4) (gaussianReal 0 1) := by
    simpa only [id_eq, Real.norm_eq_abs] using h.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity)).symm

theorem lintegral_pow_four_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ 4) ∂P) =
      ENNReal.ofReal ((v : ℝ) ^ 2 * gaussianFourthMoment) := by
  have h₀ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, by rw [Measure.map_id]⟩
  have h := gaussianReal_const_mul h₀ (√(v : ℝ))
  have hv : NNReal.mk ((√(v : ℝ)) ^ 2) (sq_nonneg _) = v :=
    NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hscaled : HasLaw (fun z : ℝ ↦ √(v : ℝ) * z) (gaussianReal 0 v) (gaussianReal 0 1) := by
    rw [hv, mul_one, mul_zero] at h
    exact h
  have hm : Measurable (fun z : ℝ ↦ ENNReal.ofReal (|z| ^ 4)) := by fun_prop
  rw [hX.lintegral_comp hm.aemeasurable, ← hscaled.lintegral_comp hm.aemeasurable]
  have hpow : (√(v : ℝ)) ^ 4 = (v : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt v.coe_nonneg]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (v : ℝ)), mul_pow, hpow,
    ENNReal.ofReal_mul (sq_nonneg (v : ℝ))]
  rw [lintegral_const_mul _ hm, lintegral_standardGaussian_pow_four]

/-- A fourth-moment tail bound that keeps the square of the variance explicit. -/
theorem measure_abs_ge_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {r : ℝ} (hr : 0 < r) :
    P {ω | r ≤ |X ω|} ≤ ENNReal.ofReal ((v : ℝ) ^ 2 * gaussianFourthMoment / r ^ 4) := by
  have hf : AEMeasurable (fun ω ↦ ENNReal.ofReal (|X ω| ^ 4)) P :=
    (show Measurable (fun z : ℝ ↦ ENNReal.ofReal (|z| ^ 4)) from by fun_prop).comp_aemeasurable
      hX.aemeasurable
  have hthreshold : ENNReal.ofReal (r ^ 4) ≠ 0 := by positivity
  refine (measure_mono (fun ω hω ↦ ?_)).trans
    ((meas_ge_le_lintegral_div hf hthreshold ENNReal.ofReal_ne_top).trans_eq ?_)
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hω _)
  · rw [lintegral_pow_four_of_hasLaw_gaussianReal hX, ENNReal.ofReal_div_of_pos (by positivity)]

end HalfSpaceKPZ
