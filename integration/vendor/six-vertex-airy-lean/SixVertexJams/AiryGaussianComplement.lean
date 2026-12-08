import SixVertexJams.AiryDecay
import Mathlib.Analysis.Fourier.Inversion

/-! # Fourier pairing of two damped Airy waves -/

namespace SixVertexJams.Airy

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace Topology ComplexConjugate

noncomputable section

private def airyFourierShape (c x t : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-(c * (2*Real.pi*t)^2)) +
    Complex.ofReal ((c^2-x)*(2*Real.pi*t) - (2*Real.pi*t)^3/3) * Complex.I)

private def airyDamped (c x s : ℝ) : ℂ :=
  (Real.exp (c*(x+s) - c^3/3) * ai (x+s) : ℝ)

private theorem continuous_airyFourierShape (c x : ℝ) : Continuous (airyFourierShape c x) := by
  unfold airyFourierShape
  fun_prop

private theorem integrable_airyFourierShape {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (airyFourierShape c x) := by
  have hNorm (t : ℝ) : ‖airyFourierShape c x t‖ = Real.exp (-c*(2*Real.pi*t)^2) := by
    rw [airyFourierShape, Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, neg_mul]
  have hInt := (integrable_exp_neg_mul_sq hc).comp_mul_left' (by positivity : 2*Real.pi ≠ 0)
  exact hInt.mono' (continuous_airyFourierShape c x).aestronglyMeasurable
    (ae_of_all _ fun t => le_of_eq (hNorm t))

private theorem integral_airyVertical_eq_real (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, airyVertical x c t) = ((2 * Real.pi * ai x : ℝ) : ℂ) := by
  let H := airyVertical x c
  have hneg (t : ℝ) : H (-t) = conj (H t) := by
    unfold H airyVertical airyEntire
    simp only [← Complex.exp_conj, map_sub, map_pow, map_mul, map_add, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]
    ring_nf
  have he : (∫ t : ℝ, H (-t)) = ∫ t : ℝ, H t := by
    have h := Measure.integral_comp_mul_left H (-1 : ℝ)
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using h
  simp_rw [hneg, integral_conj] at he
  have hi : (∫ t : ℝ, H t).im = 0 := by
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h
    linarith
  have hr := ai_eq_vertical x hc
  change ai x = (∫ t : ℝ, H t).re / (2 * Real.pi) at hr
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact ((eq_div_iff (show 2 * Real.pi ≠ 0 by positivity)).mp hr).symm.trans (mul_comm _ _)
  · exact hi

private theorem fourier_airyFourierShape {c : ℝ} (hc : 0 < c) (x : ℝ) :
    𝓕 (airyFourierShape c x) = airyDamped c x := by
  funext s
  let A := Real.exp (c*(x+s)-c^3/3)
  let H := airyVertical (x+s) c
  have he (t : ℝ) :
      Complex.exp (((-2 * Real.pi * inner ℝ t s : ℝ) : ℂ) * Complex.I) • airyFourierShape c x t =
        (A : ℂ) * H (2*Real.pi*t) := by
    unfold H A airyVertical airyEntire airyFourierShape
    rw [smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [RCLike.inner_apply']
    push_cast
    -- Expanding the real and imaginary parts avoids choosing a branch.
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, pow_succ]
      ring
    · simp [Complex.mul_re, Complex.mul_im, pow_succ]
      ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [show ∀ t : ℝ, inner ℝ t s = t * s by intro t; rw [RCLike.inner_apply']; simp [mul_comm]] at he
  simp only [mul_assoc] at he ⊢
  simp_rw [he, ← mul_assoc]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2*Real.pi))]
  have hH : (∫ t : ℝ, H t) = ((2*Real.pi*ai (x+s) : ℝ) : ℂ) :=
    integral_airyVertical_eq_real (x+s) hc
  rw [hH]
  unfold airyDamped A
  rw [Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem integrable_airyDamped {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (airyDamped c x) := by
  have hM : Measurable (airyDamped c x) := by
    apply Complex.continuous_ofReal.measurable.comp
    exact (by fun_prop : Measurable (fun s => Real.exp (c*(x+s)-c^3/3))).mul
      (measurable_ai.comp (by fun_prop))
  have hB {d : ℝ} (hd : 0 < d) :
      ∃ C, 0 ≤ C ∧ ∀ s, ‖airyDamped c x s‖ ≤ C * Real.exp ((c-d)*s) := by
    obtain ⟨K,hK,hK'⟩ := exists_ai_exp_bound hd
    refine ⟨K*Real.exp ((c-d)*x-c^3/3), by positivity, fun s => ?_⟩
    rw [airyDamped, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (hK' (x+s)) (Real.exp_pos _).le).trans_eq
    calc
      _ = K * Real.exp ((c*(x+s)-c^3/3) + -d*(x+s)) := by rw [Real.exp_add]; ring
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  obtain ⟨R, _, hR⟩ := hB (show 0 < 2*c by positivity)
  obtain ⟨S, _, hS⟩ := hB (half_pos hc)
  have hr : IntegrableOn (airyDamped c x) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (show c-2*c < 0 by linarith) 0).const_mul R).mono'
      hM.aestronglyMeasurable
    exact ae_of_all _ hR
  have hs : IntegrableOn (airyDamped c x) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (show 0 < c-c/2 by linarith) 0).const_mul S).mono'
      hM.aestronglyMeasurable
    exact ae_of_all _ hS
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hs.union hr

private theorem airy_fourier_pair {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    (∫ s : ℝ, airyDamped c x s * airyDamped c y s) =
      ∫ t : ℝ, airyFourierShape c x t * airyFourierShape c y (-t) := by
  let f := airyFourierShape c x
  let g := airyFourierShape c y
  have hf : Integrable f := integrable_airyFourierShape hc x
  have hg : Integrable g := integrable_airyFourierShape hc y
  have hf' : 𝓕 f = airyDamped c x := fourier_airyFourierShape hc x
  have hg' : 𝓕 g = airyDamped c y := fourier_airyFourierShape hc y
  have hgI : Integrable (𝓕 g) := hg' ▸ integrable_airyDamped hc y
  have hInv : 𝓕⁻ (𝓕 g) = g := (continuous_airyFourierShape c y).fourierInv_fourier_eq hg hgI
  have hInv' (t : ℝ) : 𝓕 (𝓕 g) t = g (-t) := by
    have h := congrFun hInv (-t)
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using h
  have hFlip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact real_inner_comm a b
  have hL : Continuous (fun p : ℝ × ℝ => inner ℝ p.1 p.2) := continuous_fst.inner continuous_snd
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar hL hf hgI
  rw [hFlip] at h
  change ∫ s : ℝ, (𝓕 f s) * (𝓕 g s) = ∫ t : ℝ, f t * 𝓕 (𝓕 g) t at h
  simp_rw [hInv', hf', hg'] at h
  exact h

/-- The full-line exponentially weighted Airy pairing is a Gaussian,
with the spatial and cubic gauge in closed form. -/
theorem integral_exp_mul_ai_mul_ai {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    (∫ s : ℝ, Real.exp (d*s) * ai (x+s) * ai (y+s)) =
      (Real.sqrt (Real.pi / d) / (2*Real.pi)) *
        Real.exp (d^3/12 - d*(x+y)/2 - (x-y)^2/(4*d)) := by
  let c := d/2
  have hc : 0 < c := half_pos hd
  let B := Real.exp (c*(x+y)-2*c^3/3)
  have hB : 0 < B := Real.exp_pos _
  have hLeft (s : ℝ) : airyDamped c x s * airyDamped c y s =
      ((B * (Real.exp (d*s) * ai (x+s) * ai (y+s)) : ℝ) : ℂ) := by
    unfold airyDamped B
    rw [← Complex.ofReal_mul]
    congr 1
    rw [show c*(x+s)-c^3/3 = (c*x-c^3/3)+c*s by ring,
      show c*(y+s)-c^3/3 = (c*y-c^3/3)+c*s by ring, Real.exp_add, Real.exp_add,
      show c*(x+y)-2*c^3/3 = (c*x-c^3/3)+(c*y-c^3/3) by ring, Real.exp_add,
      show d*s = c*s+c*s by unfold c; ring, Real.exp_add]
    ring
  let F (u : ℝ) := Complex.exp (Complex.I * ((y-x : ℝ) : ℂ) * (u : ℂ)) *
    Complex.exp (-(d : ℂ) * (u : ℂ)^2)
  have hRight (t : ℝ) : airyFourierShape c x t * airyFourierShape c y (-t) = F (2*Real.pi*t) := by
    unfold airyFourierShape F
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    unfold c
    push_cast
    ring
  have h := airy_fourier_pair hc x y
  simp_rw [hLeft, hRight] at h
  rw [integral_complex_ofReal, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2*Real.pi))] at h
  have hG : (∫ u : ℝ, F u) =
      ((Real.sqrt (Real.pi/d) * Real.exp (-(x-y)^2/(4*d)) : ℝ) : ℂ) := by
    unfold F
    rw [fourierIntegral_gaussian (show 0 < ((d : ℝ) : ℂ).re from hd) ((y-x : ℝ) : ℂ)]
    rw [Complex.ofReal_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hd.le),
      Complex.ofReal_div, Complex.ofReal_exp]
    congr 1
    · norm_num
    · congr 1
      push_cast
      ring
  rw [hG] at h
  have hR := congrArg Complex.re h
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hR
  apply (mul_right_inj' hB.ne').mp
  rw [hR]
  unfold B
  have hE : c*(x+y)-2*c^3/3 + (d^3/12 - d*(x+y)/2 - (x-y)^2/(4*d)) =
      -(x-y)^2/(4*d) := by unfold c; ring
  rw [← hE, Real.exp_add]
  ring

end

end SixVertexJams.Airy
