import AggarwalHuang.AiryDifferential
import SixVertexJams.AiryGaussianComplement

/-!
# Laplace transform of the Airy kernel diagonal

The Airy differential equation reduces the diagonal transform to the
Gaussian pairing of two Airy functions.
-/

namespace AggarwalHuang

open MeasureTheory Set Filter SixVertexJams Airy
open scoped Topology

noncomputable section

private theorem ai_sq_exp_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |ai x ^ 2| ≤ C * Real.exp (-c * x) := by
  obtain ⟨B, hB, h⟩ := exists_ai_exp_bound (half_pos hc)
  refine ⟨B ^ 2, sq_nonneg _, fun x => ?_⟩
  rw [abs_pow]
  calc
    _ ≤ (B * Real.exp (-(c / 2) * x)) ^ 2 := by gcongr; exact h x
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf

theorem airyKernel_diag_exp_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |airyKernel x x| ≤ C * Real.exp (-c * x) := by
  obtain ⟨B, hB, h⟩ := ai_sq_exp_bound hc
  let C := B * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u)
  refine ⟨C, mul_nonneg hB (integral_nonneg fun _ => Real.exp_nonneg _), fun x => ?_⟩
  have hAiInt : IntegrableOn (fun u => ai (x + u) ^ 2) (Ioi 0) := by
    simpa only [le_rfl, if_true, sub_self, mul_zero, Real.exp_zero, one_mul, pow_two] using
      extendedKernel_integrable 0 x 0 x
  have hExpInt := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  rw [airyKernel, ← show (fun u => ai (x + u) ^ 2) = fun u => ai (x + u) * ai (x + u) by
    ext u; rw [pow_two]]
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), (B * Real.exp (-c * x)) * Real.exp (-c * u) := by
      apply integral_mono hAiInt (hExpInt.const_mul _)
      intro u
      calc
        _ ≤ |ai (x + u) ^ 2| := le_abs_self _
        _ ≤ B * Real.exp (-c * (x + u)) := h (x + u)
        _ = _ := by rw [mul_add, Real.exp_add]; ring
    _ = _ := by rw [integral_const_mul]; unfold C; ring

private theorem exp_weighted_integrable_and_limits {f : ℝ → ℝ}
    (hf : Measurable f) (hDecay : ∀ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * Real.exp (-c * x))
    {d : ℝ} (hd : 0 < d) :
    Integrable (fun x => Real.exp (d * x) * f x) ∧
      Tendsto (fun x => Real.exp (d * x) * f x) atBot (𝓝 0) ∧
      Tendsto (fun x => Real.exp (d * x) * f x) atTop (𝓝 0) := by
  let g (x : ℝ) := Real.exp (d * x) * f x
  have hm : Measurable g := (by fun_prop : Measurable (fun x : ℝ => Real.exp (d * x))).mul hf
  have hBd {c C : ℝ} (h : ∀ x : ℝ, |f x| ≤ C * Real.exp (-c * x)) (x : ℝ) :
      ‖g x‖ ≤ C * Real.exp ((d - c) * x) := by
    change ‖Real.exp (d * x) * f x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (d * x) * (C * Real.exp (-c * x)) :=
        mul_le_mul_of_nonneg_left (h x) (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  obtain ⟨C₀, _, h₀⟩ := hDecay (d / 2) (half_pos hd)
  obtain ⟨C₁, _, h₁⟩ := hDecay (2 * d) (by positivity)
  have h₀' : ∀ x, ‖g x‖ ≤ C₀ * Real.exp (d / 2 * x) := by
    simpa only [show d - d / 2 = d / 2 by ring] using hBd h₀
  have h₁' : ∀ x, ‖g x‖ ≤ C₁ * Real.exp (-d * x) := by
    simpa only [show d - 2 * d = -d by ring] using hBd h₁
  refine ⟨?_, ?_, ?_⟩
  · change Integrable g
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    have hIic : IntegrableOn g (Iic 0) :=
      ((integrableOn_exp_mul_Iic (half_pos hd) 0).const_mul C₀).mono'
        hm.aestronglyMeasurable (ae_of_all _ h₀')
    have hIoi : IntegrableOn g (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul C₁).mono'
        hm.aestronglyMeasurable (ae_of_all _ h₁')
    exact hIic.union hIoi
  · apply squeeze_zero_norm h₀'
    have hT : Tendsto (fun x : ℝ => d / 2 * x) atBot atBot :=
      tendsto_id.const_mul_atBot (half_pos hd)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hT).const_mul C₀
  · apply squeeze_zero_norm h₁'
    have hT : Tendsto (fun x : ℝ => -d * x) atTop atBot := by
      simpa only [Function.comp_def, id_eq, ← neg_mul] using tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hd)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hT).const_mul C₁

theorem integrable_exp_mul_airyKernel_diag {d : ℝ} (hd : 0 < d) :
    Integrable (fun x => Real.exp (d * x) * airyKernel x x) :=
  (exp_weighted_integrable_and_limits
    ((show Differentiable ℝ (fun x => airyKernel x x) from fun x =>
      (hasDerivAt_airyKernel_diag x).differentiableAt).continuous.measurable)
    (fun _ hc => airyKernel_diag_exp_bound hc) hd).1

/-- The Laplace transform of the diagonal is the Airy heat pairing divided by its parameter. -/
theorem integral_exp_mul_airyKernel_diag {d : ℝ} (hd : 0 < d) :
    (∫ x : ℝ, Real.exp (d * x) * airyKernel x x) =
      Real.exp (d ^ 3 / 12) / (2 * Real.sqrt Real.pi * (d * Real.sqrt d)) := by
  let K (x : ℝ) := airyKernel x x
  let H (x : ℝ) := Real.exp (d * x) * ai x ^ 2
  let G (x : ℝ) := Real.exp (d * x) * K x
  have hKm : Measurable K :=
    (show Differentiable ℝ K from fun x => (hasDerivAt_airyKernel_diag x).differentiableAt).continuous.measurable
  obtain ⟨hGInt, hBot, hTop⟩ :=
    exp_weighted_integrable_and_limits hKm (fun _ hc => airyKernel_diag_exp_bound hc) hd
  have hHInt : Integrable H :=
    (exp_weighted_integrable_and_limits (measurable_ai.pow_const 2)
      (fun _ hc => ai_sq_exp_bound hc) hd).1
  have hG (x : ℝ) : HasDerivAt G (d * G x - H x) x := by
    convert ((((hasDerivAt_id x).const_mul d).exp).mul (hasDerivAt_airyKernel_diag x)) using 1
    · rfl
    · simp only [G, K, H, id_eq]
      ring
  have hInt := (hGInt.const_mul d).sub hHInt
  have h := integral_of_hasDerivAt_of_tendsto hG hInt hBot hTop
  rw [integral_sub (hGInt.const_mul d) hHInt, integral_const_mul, sub_self, sub_eq_zero] at h
  change ∫ x : ℝ, G x = _
  have hH : (∫ x : ℝ, H x) = (Real.sqrt (Real.pi / d) / (2 * Real.pi)) * Real.exp (d ^ 3 / 12) := by
    simpa only [H, zero_add, add_zero, mul_zero, zero_div, sub_self, sub_zero, zero_pow (by decide : 2 ≠ 0),
      pow_two, mul_assoc] using integral_exp_mul_ai_mul_ai hd 0 0
  apply (mul_left_cancel₀ hd.ne')
  rw [h, hH, Real.sqrt_div Real.pi_pos.le]
  have hpi := Real.sq_sqrt Real.pi_pos.le
  have hpd := Real.sqrt_pos.2 hd
  have hpp := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  nlinarith only [hpi]

end

end AggarwalHuang
