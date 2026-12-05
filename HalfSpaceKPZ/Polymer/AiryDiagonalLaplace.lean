module

public import HalfSpaceKPZ.Polymer.AiryContour
public import HalfSpaceKPZ.Polymer.FourierPlancherelIntegral

/-! # The Laplace transform of the Airy diagonal -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped FourierTransform

namespace HalfSpaceKPZ.Polymer

private theorem airyFourierMultiplier_energy {a : ℝ} (ha : 0 < a) :
    Integrable (airyFourierMultiplier a) ∧ MemLp (airyFourierMultiplier a) 2 := by
  let b := a*(2*π)^2
  have hb : 0 < b := by unfold b; positivity
  have hnorm (ξ : ℝ) : ‖airyFourierMultiplier a ξ‖ = exp (a^3/3)*exp (-b*ξ^2) := by
    rw [norm_airyFourierMultiplier]
    congr 2
    unfold b
    ring
  constructor
  · refine ((integrable_exp_neg_mul_sq hb).const_mul (exp (a^3/3))).mono'
      (continuous_airyFourierMultiplier a).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ξ ↦ (hnorm ξ).le
  · apply (memLp_two_iff_integrable_sq_norm
      (continuous_airyFourierMultiplier a).aestronglyMeasurable).mpr
    have he (ξ : ℝ) : ‖airyFourierMultiplier a ξ‖^2 =
        exp (a^3/3)^2*exp (-(2*b)*ξ^2) := by
      rw [hnorm,mul_pow,← exp_natCast_mul,← exp_natCast_mul]
      push_cast
      ring_nf
    simp_rw [he]
    exact (integrable_exp_neg_mul_sq (mul_pos two_pos hb)).const_mul (exp (a^3/3)^2)

private theorem weighted_airyAi_sq_eq_fourier_norm_sq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    exp (s*x)*(airyAi x)^2 = ‖𝓕 (airyFourierMultiplier (s/2)) x‖^2 := by
  have ha : 0 < s/2 := by positivity
  have h := congrArg (fun z : ℂ ↦ ‖z‖^2) (ofReal_airyAi_eq_fourier ha x)
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_mul,mul_pow,
    abs_of_nonneg (exp_nonneg _),← exp_natCast_mul] at h
  rw [h,← mul_assoc,← exp_add]
  push_cast
  rw [show s*x+2*(-(s/2)*x) = 0 by ring,exp_zero,one_mul]

/-- The exponentially tilted Airy square is integrable for every positive tilt. -/
theorem integrable_exp_mul_airyAi_sq {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ exp (s*x)*(airyAi x)^2) := by
  obtain ⟨hI,hII⟩ := airyFourierMultiplier_energy (show 0 < s/2 by positivity)
  have hf := memLp_fourier_integral hI hII
  simp_rw [weighted_airyAi_sq_eq_fourier_norm_sq hs]
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- Exact Laplace normalization of the Airy square by Plancherel and the
Gaussian integral. -/
theorem integral_exp_mul_airyAi_sq {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ, exp (s*x)*(airyAi x)^2) = exp (s^3/12)*sqrt (π/(s*(2*π)^2)) := by
  obtain ⟨hI,hII⟩ := airyFourierMultiplier_energy (show 0 < s/2 by positivity)
  simp_rw [weighted_airyAi_sq_eq_fourier_norm_sq hs]
  rw [integral_norm_sq_fourier_eq hI hII]
  have hn (ξ : ℝ) : ‖airyFourierMultiplier (s/2) ξ‖^2 =
      exp (s^3/12)*exp (-(s*(2*π)^2)*ξ^2) := by
    rw [norm_airyFourierMultiplier,mul_pow,← exp_natCast_mul,← exp_natCast_mul]
    push_cast
    congr 2 <;> ring
  simp_rw [hn,integral_const_mul,integral_gaussian]

private theorem integral_exp_mul_airyAi_sq_translate {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Integrable (fun x : ℝ ↦ exp (s*x)*(airyAi (x+u))^2) ∧
    (∫ x : ℝ, exp (s*x)*(airyAi (x+u))^2) = exp (-s*u)*(∫ x : ℝ, exp (s*x)*(airyAi x)^2) := by
  let f (x : ℝ) := exp (s*x)*(airyAi x)^2
  let g (x : ℝ) := x+u
  have hG : MeasurePreserving g (volume : Measure ℝ) volume := measurePreserving_add_right volume u
  have hge : MeasurableEmbedding g := (Homeomorph.addRight u).isClosedEmbedding.measurableEmbedding
  have he (x : ℝ) : exp (s*x)*(airyAi (x+u))^2 = exp (-s*u)*f (g x) := by
    unfold g f
    rw [← mul_assoc,← exp_add]
    congr 2
    ring
  simp_rw [he]
  refine ⟨((hG.integrable_comp_emb hge).mpr (integrable_exp_mul_airyAi_sq hs)).const_mul _,?_⟩
  rw [integral_const_mul]
  congr 1
  exact hG.integral_comp hge f

/-- On each positive tilt, the Laplace transform of the Airy kernel diagonal
is the Laplace transform of the Airy square divided by the tilt. -/
theorem integral_exp_mul_airyKernel_diagonal {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ exp (s*x)*airyKernel x x) ∧
    (∫ x : ℝ, exp (s*x)*airyKernel x x) = s⁻¹*exp (s^3/12)*sqrt (π/(s*(2*π)^2)) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f (p : ℝ × ℝ) := exp (s*p.2)*(airyAi (p.2+p.1))^2
  let I := ∫ x : ℝ, exp (s*x)*(airyAi x)^2
  have hI : Integrable f (μ.prod volume) := by
    have hcf : Continuous f := (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ exp (s*p.2))).mul
      ((continuous_airyAi.comp (continuous_snd.add continuous_fst)).pow 2)
    apply (integrable_prod_iff hcf.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun u ↦ (integral_exp_mul_airyAi_sq_translate hs u).1,?_⟩
    have he (u : ℝ) : (∫ x : ℝ, ‖f (u,x)‖) = exp (-s*u)*I := by
      unfold f
      simp_rw [Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) (sq_nonneg _))]
      exact (integral_exp_mul_airyAi_sq_translate hs u).2
    simp_rw [he]
    exact (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).mul_const _
  have e (x : ℝ) : exp (s*x)*airyKernel x x = ∫ u, f (u,x) ∂μ := by
    unfold f airyKernel μ
    rw [← integral_const_mul]
    simp only [pow_two]
  simp_rw [e]
  refine ⟨hI.swap.integral_prod_left,?_⟩
  have hSwap := integral_integral_swap (f := fun u x ↦ f (u,x)) hI
  rw [← hSwap]
  have he (u : ℝ) : (∫ x : ℝ, f (u,x)) = exp (-s*u)*I :=
    (integral_exp_mul_airyAi_sq_translate hs u).2
  simp_rw [he]
  unfold μ I
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hs),mul_zero,exp_zero,
    neg_div_neg_eq,one_div,integral_exp_mul_airyAi_sq hs,mul_assoc]

end HalfSpaceKPZ.Polymer
