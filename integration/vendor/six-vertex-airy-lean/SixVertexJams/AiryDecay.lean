import SixVertexJams.AiryKernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrability of the Airy contour and extended kernel
-/

namespace SixVertexJams.Airy

open MeasureTheory Set Filter Complex
open scoped Topology Interval

noncomputable section

theorem norm_airyVertical (x c u : ℝ) : ‖airyVertical x c u‖ =
    Real.exp (c ^ 3 / 3 - x * c - c * u ^ 2) := by
  rw [airyVertical, airyEntire, Complex.norm_exp, pow_succ, pow_two]
  congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  ring

theorem integrable_airyVertical (x : ℝ) {c : ℝ} (hc : 0 < c) : Integrable (airyVertical x c) := by
  have h : Continuous (airyVertical x c) := by unfold airyVertical airyEntire; fun_prop
  apply ((integrable_exp_neg_mul_sq hc).const_mul (Real.exp (c ^ 3 / 3 - x * c))).mono'
    h.aestronglyMeasurable
  filter_upwards with u
  rw [norm_airyVertical, show c ^ 3 / 3 - x * c - c * u ^ 2 = c ^ 3 / 3 - x * c + -c * u ^ 2 by ring,
    Real.exp_add]

private theorem tendsto_airyHorizontal (x : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) :
    Tendsto (fun T : ℝ => ∫ r in a..b, airyVertical x r (sgn * T)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun u : ℝ => u ^ 3 / 3 - x * u) (Icc a b) by fun_prop)
  have hLe (T : ℝ) : ‖∫ r in a..b, airyVertical x r (sgn * T)‖ ≤
      Real.exp (M - a * T ^ 2) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le hab] at hr
    have hh := hM (mem_image_of_mem (fun r : ℝ => r ^ 3 / 3 - x * r) (Ioc_subset_Icc_self hr))
    rw [norm_airyVertical, mul_pow, hsgn, one_mul]
    exact Real.exp_le_exp.mpr (sub_le_sub hh (mul_le_mul_of_nonneg_right hr.1.le (sq_nonneg T)))
  apply squeeze_zero_norm hLe
  have hA : Tendsto (fun T : ℝ => a * T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop ha
  have hB : Tendsto (fun T : ℝ => M - a * T ^ 2) atTop atBot := by
    simpa only [sub_eq_add_neg,Function.comp_def] using tendsto_atBot_add_const_left _ M (tendsto_neg_atTop_atBot.comp hA)
  simpa only [zero_mul,Function.comp_def] using (Real.tendsto_exp_atBot.comp hB).mul_const |b - a|

/-- The Airy vertical-line integral is independent of its positive real offset. -/
theorem integral_airyVertical_eq (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ, airyVertical x a t) = ∫ t : ℝ, airyVertical x b t := by
  suffices h : ∀ {c d : ℝ}, 0 < c → c ≤ d → (∫ t : ℝ, airyVertical x c t) = ∫ t : ℝ, airyVertical x d t by
    rcases le_total a b with h₁ | h₁
    · exact h ha h₁
    · exact (h hb h₁).symm
  intro c d hc hcd
  have hd : 0 < d := hc.trans_le hcd
  let Hminus (T : ℝ) := ∫ u in c..d, airyVertical x u (-T)
  let Hplus (T : ℝ) := ∫ u in c..d, airyVertical x u T
  let Vc (T : ℝ) := ∫ u in -T..T, airyVertical x c u
  let Vd (T : ℝ) := ∫ u in -T..T, airyVertical x d u
  have hHol : Differentiable ℂ (airyEntire x) := by unfold airyEntire; fun_prop
  have hRect (T : ℝ) : Hminus T - Hplus T + I • Vd T - I • Vc T = 0 := by
    simpa only [Hminus, Hplus, Vc, Vd, airyVertical] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (airyEntire x) (⟨c, -T⟩ : ℂ)
        (⟨d, T⟩ : ℂ) hHol.differentiableOn
  have h₁ : Tendsto Hminus atTop (𝓝 0) := by
    simpa only [Hminus, neg_one_mul] using tendsto_airyHorizontal x hc hcd (-1) (by norm_num)
  have h₂ : Tendsto Hplus atTop (𝓝 0) := by
    simpa only [Hplus, one_mul] using tendsto_airyHorizontal x hc hcd 1 (by norm_num)
  have h₃ : Tendsto Vd atTop (𝓝 (∫ t : ℝ, airyVertical x d t)) :=
    intervalIntegral_tendsto_integral (integrable_airyVertical x hd) tendsto_neg_atTop_atBot tendsto_id
  have h₄ : Tendsto Vc atTop (𝓝 (∫ t : ℝ, airyVertical x c t)) :=
    intervalIntegral_tendsto_integral (integrable_airyVertical x hc) tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((h₁.sub h₂).add (h₃.const_smul I)).sub (h₄.const_smul I)
  have hz : I • (∫ t : ℝ, airyVertical x d t) - I • (∫ t : ℝ, airyVertical x c t) = 0 := by
    simpa only [sub_self, zero_add] using tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun T => (hRect T).symm)
  rw [← smul_sub, smul_eq_mul, mul_eq_zero] at hz
  exact (sub_eq_zero.mp (hz.resolve_left I_ne_zero)).symm

theorem ai_eq_vertical (x : ℝ) {c : ℝ} (hc : 0 < c) :
    ai x = (∫ t : ℝ, airyVertical x c t).re / (2 * Real.pi) := by
  rw [ai, integral_airyVertical_eq x zero_lt_one hc]

/-- Exponential Airy bound for every positive vertical-line offset. -/
theorem exists_ai_exp_bound {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |ai x| ≤ K * Real.exp (-c * x) := by
  let G := ∫ u : ℝ, Real.exp (-c * u ^ 2)
  let K := Real.exp (c ^ 3 / 3) * G / (2 * Real.pi)
  have hG : 0 ≤ G := integral_nonneg fun _ => Real.exp_nonneg _
  have hPi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨K, div_nonneg (mul_nonneg (Real.exp_nonneg _) hG) hPi.le, ?_⟩
  intro x
  rw [ai_eq_vertical x hc, abs_div, abs_of_pos hPi]
  calc
    _ ≤ (∫ t : ℝ, ‖airyVertical x c t‖) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)) hPi.le
    _ = _ := by
      simp_rw [norm_airyVertical, show ∀ u : ℝ, c ^ 3 / 3 - x * c - c * u ^ 2 =
        (c ^ 3 / 3 + -(c * x)) + -(c * u ^ 2) from fun _ => by ring, Real.exp_add, ← neg_mul]
      rw [integral_const_mul]
      dsimp [K, G]
      ring

private theorem norm_airyIntegrand_le {c K : ℝ} (hK : 0 ≤ K)
    (hAi : ∀ x : ℝ, |ai x| ≤ K * Real.exp (-c * x)) (s x t y u : ℝ) :
    ‖Real.exp (u * (t - s)) * ai (x + u) * ai (y + u)‖ ≤
      K ^ 2 * Real.exp (-c * (x + y)) * Real.exp ((t - s - 2 * c) * u) := by
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (u * (t - s)) * (K * Real.exp (-c * (x + u))) * (K * Real.exp (-c * (y + u))) := by
      gcongr <;> apply hAi
    _ = _ := by
      have he : Real.exp (u * (t - s)) * Real.exp (-c * (x + u)) * Real.exp (-c * (y + u)) =
        Real.exp (-c * (x + y)) * Real.exp ((t - s - 2 * c) * u) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = K ^ 2 * (Real.exp (u * (t - s)) * Real.exp (-c * (x + u)) * Real.exp (-c * (y + u))) := by ring
        _ = _ := by rw [he]; ring

private theorem airyDecay_integrable_bound (s t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧
      IntegrableOn (fun u : ℝ => Real.exp ((t - s - 2 * c) * u))
        (if t ≤ s then Ioi 0 else Iio 0) ∧
      ∀ x y u : ℝ, ‖Real.exp (u * (t - s)) * ai (x + u) * ai (y + u)‖ ≤
        K ^ 2 * Real.exp (-c * (x + y)) * Real.exp ((t - s - 2 * c) * u) := by
  let c := if t ≤ s then (1 : ℝ) else (t - s) / 4
  have hc : 0 < c := by
    dsimp [c]
    split_ifs with h
    · exact zero_lt_one
    · linarith [lt_of_not_ge h]
  obtain ⟨K, hK, hAi⟩ := exists_ai_exp_bound hc
  refine ⟨c, K, hc, hK, ?_, fun x y u => norm_airyIntegrand_le hK hAi s x t y u⟩
  by_cases h : t ≤ s
  · rw [if_pos h]
    apply integrableOn_exp_mul_Ioi
    dsimp only [c]
    rw [if_pos h]
    linarith
  · rw [if_neg h]
    apply IntegrableOn.mono_set (t := Iic 0) _ Iio_subset_Iic_self
    apply integrableOn_exp_mul_Iic
    dsimp only [c]
    rw [if_neg h]
    linarith [lt_of_not_ge h]

/-- Both Airy kernel integrals in the definition converge absolutely. -/
theorem extendedKernel_integrable (s x t y : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (u * (t - s)) * ai (x + u) * ai (y + u))
      (if t ≤ s then Ioi 0 else Iio 0) := by
  obtain ⟨c, K, _, _, hInt, hBd⟩ := airyDecay_integrable_bound s t
  have hF : Measurable (fun u : ℝ => Real.exp (u * (t - s)) * ai (x + u) * ai (y + u)) :=
    ((by fun_prop : Measurable (fun u : ℝ => Real.exp (u * (t - s)))).mul
      (measurable_ai.comp (measurable_const.add measurable_id))).mul
      (measurable_ai.comp (measurable_const.add measurable_id))
  exact (hInt.const_mul (K ^ 2 * Real.exp (-c * (x + y)))).mono'
    hF.aestronglyMeasurable (Eventually.of_forall (hBd x y))

/-- Exponential decay in both spatial coordinates at any fixed pair of times. -/
theorem exists_extendedKernel_exp_bound (s t : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ x y : ℝ, |extendedKernel s x t y| ≤ K * Real.exp (-c * (x + y)) := by
  obtain ⟨c, B, hc, hB, hInt, hBd⟩ := airyDecay_integrable_bound s t
  let A : Set ℝ := if t ≤ s then Ioi 0 else Iio 0
  let G := ∫ u in A, Real.exp ((t - s - 2 * c) * u)
  have hG : 0 ≤ G := integral_nonneg fun _ => Real.exp_nonneg _
  refine ⟨c, B ^ 2 * G, hc, mul_nonneg (sq_nonneg B) hG, ?_⟩
  intro x y
  let f (u : ℝ) := Real.exp (u * (t - s)) * ai (x + u) * ai (y + u)
  have hA : |extendedKernel s x t y| = ‖∫ u in A, f u‖ := by
    by_cases h : t ≤ s
    · simp only [extendedKernel, A, f, if_pos h, Real.norm_eq_abs]
    · simp only [extendedKernel, A, f, if_neg h, abs_neg, Real.norm_eq_abs]
  have hf : IntegrableOn f A := extendedKernel_integrable s x t y
  rw [hA]
  calc
    _ ≤ ∫ u in A, ‖f u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in A, B ^ 2 * Real.exp (-c * (x + y)) * Real.exp ((t - s - 2 * c) * u) :=
      integral_mono hf.norm (hInt.const_mul _) (hBd x y)
    _ = _ := by
      rw [integral_const_mul]
      change B ^ 2 * Real.exp (-c * (x + y)) * G = _
      ring

end

end SixVertexJams.Airy
