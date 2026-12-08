import Mathlib.Analysis.Fourier.Inversion

/-!
# Plancherel for integrable functions with integrable transform

The normalization used by the paper is obtained from Mathlib's Fourier
inversion and bilinear exchange theorem. Only the class of continuous
integrable functions with integrable Fourier transform is needed here.
-/

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

namespace SixVertexJams

noncomputable section

/-- Fourier transform with angular frequency, without (2π) in the phase. -/
def angularFourier (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(y : ℂ) * Complex.I * x) * f x

theorem fourierIntegral_eq_angularFourier (f : ℝ → ℂ) (y : ℝ) :
    (𝓕 f) y = angularFourier f (2 * Real.pi * y) := by
  unfold angularFourier
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem fourierIntegral_conj (f : ℝ → ℂ) (x : ℝ) :
    (𝓕 (fun y => conj (f y))) x = conj ((𝓕⁻ f) x) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

private theorem fourierIntegralInv_norm_le (f : ℝ → ℂ) (x : ℝ) :
    ‖(𝓕⁻ f) x‖ ≤ ∫ y : ℝ, ‖f y‖ := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y => ?_))
  simp [Complex.norm_exp, Complex.mul_re]

set_option maxHeartbeats 1000000 in
private theorem continuous_fourier_plancherel {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hF : Integrable (𝓕 f)) :
    (Integrable (fun x => ‖f x‖ ^ 2)) ∧
      (∫ x : ℝ, ‖f x‖ ^ 2) = ∫ y : ℝ, ‖(𝓕 f) y‖ ^ 2 := by
  have hInv (x : ℝ) : (𝓕⁻ (𝓕 f)) x = f x := hf.fourierInv_fourier_eq hF hc.continuousAt
  have hg : Integrable (fun y => conj ((𝓕 f) y)) := by
    apply (integrable_norm_iff (Complex.continuous_conj.comp_aestronglyMeasurable hF.1)).mp
    simpa only [Complex.norm_conj] using hF.norm
  have hB := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg
  have hB' : (∫ y : ℝ, (𝓕 f) y * conj ((𝓕 f) y)) = ∫ x : ℝ, f x * conj (f x) := by
    have fourierStd (g : ℝ → ℂ) (x : ℝ) :
        VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) g x = 𝓕 g x := rfl
    simpa only [flip_innerₗ, fourierStd, smul_eq_mul, fourierIntegral_conj, hInv] using hB
  constructor
  · refine (hf.norm.const_mul (∫ y : ℝ, ‖(𝓕 f) y‖)).mono'
      (hc.norm.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    have h := fourierIntegralInv_norm_le (𝓕 f) x
    rw [hInv x] at h
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal] at hB'
    exact (Complex.ofReal_injective hB').symm

/-- Angular-frequency Plancherel formula for the integrable-transform class. -/
theorem angularFourier_plancherel {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hF : Integrable (angularFourier f)) :
    (Integrable (fun x => ‖f x‖ ^ 2)) ∧
      (∫ x : ℝ, ‖f x‖ ^ 2) = (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖angularFourier f y‖ ^ 2 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hF' : Integrable (𝓕 f) := by
    rw [show (𝓕 f) = fun y => angularFourier f (2 * Real.pi * y) from
      funext (fourierIntegral_eq_angularFourier f)]
    exact hF.comp_mul_left' hp.ne'
  obtain ⟨hInt, hEq⟩ := continuous_fourier_plancherel hf hc hF'
  refine ⟨hInt, ?_⟩
  simp_rw [fourierIntegral_eq_angularFourier] at hEq
  rw [hEq]
  simpa only [abs_of_pos (inv_pos.mpr hp), smul_eq_mul] using
    Measure.integral_comp_mul_left (fun y : ℝ => ‖angularFourier f y‖ ^ 2) (2 * Real.pi)

end

end SixVertexJams
