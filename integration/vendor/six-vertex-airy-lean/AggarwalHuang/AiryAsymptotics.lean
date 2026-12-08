import AggarwalHuang.AiryCounting
import AggarwalHuang.AiryLaplace
import AggarwalHuang.AiryNegativeEnergy

/-!
# The leading coefficient and error of the Airy count mean

The exact diagonal Laplace transform identifies the amplitude left by the
negative-tail energy estimate. The exact primitive for the diagonal then
gives a bounded error for the integrated mean.
-/

namespace AggarwalHuang

open MeasureTheory Set Filter SixVertexJams Airy LineEnsemble
open scoped Topology

noncomputable section

private theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem integrableOn_exp_sqrt_Ioi {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun x => Real.exp (-d * x) * Real.sqrt x) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1 / 2)
    (by norm_num) zero_lt_one hd
  simpa only [Real.sqrt_eq_rpow, Real.rpow_one, mul_comm] using h

private theorem integral_exp_sqrt_Ioi {d : ℝ} (hd : 0 < d) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-d * x) * Real.sqrt x) =
      Real.sqrt Real.pi / (2 * (d * Real.sqrt d)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hd
  simp_rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← neg_mul, mul_comm (Real.sqrt _)] at h
  rw [h, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, one_div, Real.inv_rpow hd.le,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, rpow_three_halves_eq_mul_sqrt hd]
  ring

private theorem exp_sqrt_neg_integral {d : ℝ} (hd : 0 < d) :
    Integrable (fun x => Real.exp (d * x) * Real.sqrt (-x)) ∧
      (∫ x : ℝ, Real.exp (d * x) * Real.sqrt (-x)) =
        Real.sqrt Real.pi / (2 * (d * Real.sqrt d)) := by
  have hp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  let f (x : ℝ) := Real.exp (d * x) * Real.sqrt (-x)
  have hPre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by
    ext x
    simp
  have hfIci : IntegrableOn (fun x => Real.exp (-d * x) * Real.sqrt x) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (b := 0) (hb := enorm_ne_top)).2
      (integrableOn_exp_sqrt_Ioi hd)
  have hfIic : IntegrableOn f (Iic 0) := by
    have hc : IntegrableOn (f ∘ (Neg.neg : ℝ → ℝ)) (Neg.neg ⁻¹' Iic (0 : ℝ)) := by
      simpa only [hPre, f, Function.comp_def, neg_neg, mul_neg, neg_mul] using hfIci
    exact (hp.integrableOn_comp_preimage he).1 hc
  have hfIoi : IntegrableOn f (Ioi 0) := by
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    simp [f, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx.le)]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hfIic.union hfIoi
  · rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hfIic hfIoi]
    have hZero : (∫ x in Ioi (0 : ℝ), f x) = 0 := by
      calc
        _ = ∫ x in Ioi (0 : ℝ), (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          simp [f, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx.le)]
        _ = 0 := integral_zero _ _
    have hMove := hp.setIntegral_preimage_emb he f (Iic 0)
    rw [hZero, add_zero, ← hMove, hPre, integral_Ici_eq_integral_Ioi]
    simpa only [f, neg_neg, mul_neg, neg_mul] using integral_exp_sqrt_Ioi hd

private theorem airyKernel_negative_residual_bounded {ℓ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ≥ 1, |airyKernel (-x) (-x) - ℓ * Real.sqrt x| ≤ C / x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≤ 0, |airyKernel x x - ℓ * Real.sqrt (-x)| ≤ B := by
  let f (x : ℝ) := |airyKernel x x - ℓ * Real.sqrt (-x)|
  have hK : Continuous (fun x => airyKernel x x) :=
    (show Differentiable ℝ (fun x => airyKernel x x) from fun x =>
      (hasDerivAt_airyKernel_diag x).differentiableAt).continuous
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).bddAbove_image hf.continuousOn
  refine ⟨max C M, hC.trans (le_max_left _ _), fun x hx => ?_⟩
  by_cases hx' : x ≤ -1
  · have hs : 1 ≤ -x := by linarith
    have hh := h (-x) hs
    rw [neg_neg] at hh
    refine hh.trans ((div_le_self hC hs).trans (le_max_left _ _))
  · have hxI : x ∈ Icc (-1) 0 := ⟨(lt_of_not_ge hx').le, hx⟩
    exact (hM (mem_image_of_mem f hxI)).trans (le_max_right _ _)

private theorem laplace_airyKernel_residual_bound {ℓ B C d : ℝ} (hd : 0 < d) (hd₁ : d < 1)
    (hC : 0 ≤ C)
    (h₀ : ∀ x ≤ 0, |airyKernel x x - ℓ * Real.sqrt (-x)| ≤ B)
    (h₁ : ∀ x : ℝ, |airyKernel x x| ≤ C * Real.exp (-2 * x)) :
    |Real.exp (d ^ 3 / 12) / (2 * Real.sqrt Real.pi) - ℓ * (Real.sqrt Real.pi / 2)| ≤
      B * Real.sqrt d + C * (d * Real.sqrt d) := by
  let r (x : ℝ) := Real.exp (d * x) * (airyKernel x x - ℓ * Real.sqrt (-x))
  have hre : r = fun x => Real.exp (d * x) * airyKernel x x -
      ℓ * (Real.exp (d * x) * Real.sqrt (-x)) := by
    funext x
    unfold r
    ring
  have hExp := exp_sqrt_neg_integral hd
  have hK := integrable_exp_mul_airyKernel_diag hd
  have hr : Integrable r := by
    rw [hre]
    exact hK.sub (hExp.1.const_mul ℓ)
  have hRIic : |∫ x in Iic (0 : ℝ), r x| ≤ B / d := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hd 0).const_mul B) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (measurableSet_Iic (a := (0 : ℝ)))] with x hx
      change |Real.exp (d * x) * (airyKernel x x - ℓ * Real.sqrt (-x))| ≤ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]
      exact mul_le_mul_of_nonneg_left (h₀ x hx) (Real.exp_nonneg _)
    · rw [integral_const_mul, integral_exp_mul_Iic hd, mul_zero, Real.exp_zero, mul_one_div]
  have hRIoi : |∫ x in Ioi (0 : ℝ), r x| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
      change |Real.exp (d * x) * (airyKernel x x - ℓ * Real.sqrt (-x))| ≤ C * Real.exp (-1 * x)
      rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx.le), mul_zero, sub_zero,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (d * x) * (C * Real.exp (-2 * x)) :=
          mul_le_mul_of_nonneg_left (h₁ x) (Real.exp_nonneg _)
        _ = C * Real.exp ((d - 2) * x) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx.le)) hC
    · rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]
      norm_num
  have hBound : |∫ x : ℝ, r x| ≤ B / d + C := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hr.integrableOn hr.integrableOn]
    exact (abs_add_le _ _).trans (add_le_add hRIic hRIoi)
  have hExact : (∫ x : ℝ, r x) =
      Real.exp (d ^ 3 / 12) / (2 * Real.sqrt Real.pi * (d * Real.sqrt d)) -
        ℓ * (Real.sqrt Real.pi / (2 * (d * Real.sqrt d))) := by
    rw [hre, integral_sub hK (hExp.1.const_mul ℓ), integral_const_mul,
      integral_exp_mul_airyKernel_diag hd, hExp.2]
  have hds : 0 < d * Real.sqrt d := by positivity
  have hScaled := mul_le_mul_of_nonneg_left hBound hds.le
  rw [hExact] at hScaled
  have hLeft :
      Real.exp (d ^ 3 / 12) / (2 * Real.sqrt Real.pi) - ℓ * (Real.sqrt Real.pi / 2) =
      (d * Real.sqrt d) *
        (Real.exp (d ^ 3 / 12) / (2 * Real.sqrt Real.pi * (d * Real.sqrt d)) -
          ℓ * (Real.sqrt Real.pi / (2 * (d * Real.sqrt d)))) := by
    have := Real.sqrt_pos.2 Real.pi_pos
    field_simp
  rw [hLeft, abs_mul, abs_of_pos hds]
  refine hScaled.trans_eq ?_
  field_simp

private theorem airyKernel_negative_amplitude_eq {ℓ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ≥ 1, |airyKernel (-x) (-x) - ℓ * Real.sqrt x| ≤ C / x) : ℓ = 1 / Real.pi := by
  obtain ⟨B, hB, h₀⟩ := airyKernel_negative_residual_bounded hC h
  obtain ⟨K, hK, h₁⟩ := airyKernel_diag_exp_bound (by norm_num : (0 : ℝ) < 2)
  let f (d : ℝ) :=
    |Real.exp (d ^ 3 / 12) / (2 * Real.sqrt Real.pi) - ℓ * (Real.sqrt Real.pi / 2)|
  let g (d : ℝ) := B * Real.sqrt d + K * (d * Real.sqrt d)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hEventually : f ≤ᶠ[𝓝[Ioi (0 : ℝ)] 0] g := by
    have hpos : ∀ᶠ d in 𝓝[Ioi (0 : ℝ)] 0, d ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hsmall : ∀ᶠ d in 𝓝[Ioi (0 : ℝ)] 0, d ∈ Iio (1 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hsmall] with d hd hd₁
    exact laplace_airyKernel_residual_bound hd hd₁ hK h₀ h₁
  have hLim : f 0 ≤ g 0 := le_of_tendsto_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds hf.continuousAt)
    (tendsto_nhdsWithin_of_tendsto_nhds hg.continuousAt) hEventually
  rw [hg0] at hLim
  have hEq := sub_eq_zero.mp (abs_nonpos_iff.mp hLim)
  simp only [show (0 : ℝ) ^ 3 = 0 by norm_num, zero_div, Real.exp_zero] at hEq
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have he : (1 : ℝ) = ℓ * Real.pi := calc
    _ = (1 / (2 * Real.sqrt Real.pi)) * (2 * Real.sqrt Real.pi) := by field_simp
    _ = (ℓ * (Real.sqrt Real.pi / 2)) * (2 * Real.sqrt Real.pi) := by rw [hEq]
    _ = ℓ * Real.sqrt Real.pi ^ 2 := by ring
    _ = ℓ * Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]
  exact (eq_div_iff Real.pi_ne_zero).2 he.symm

/-- The Airy density at depth (x) is (sqrt{x}/pi) up to an inverse-linear error. -/
theorem airyKernel_negative_diag_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 1, |airyKernel (-x) (-x) - Real.sqrt x / Real.pi| ≤ C / x := by
  obtain ⟨ℓ, C, hC, h⟩ := airyKernel_negative_diag_asymptotic
  refine ⟨C, hC, fun x hx => ?_⟩
  have h' := h x hx
  rw [airyKernel_negative_amplitude_eq hC h] at h'
  simpa only [div_eq_mul_inv, one_mul, mul_comm Real.pi⁻¹] using h'

/-- The fixed-time expected Airy count at depth (x) differs from
(2x^{3/2}/(3pi)) by a bounded constant. -/
theorem airyCountAbove_mean_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure Ensemble}, IsStationaryAiryLaw μ → ∀ t x : ℝ, 1 ≤ x →
      |(∫ L, (airyCountAbove t (-x) L).toReal ∂μ) - (2 / (3 * Real.pi)) * x ^ (3 / 2 : ℝ)| ≤ C := by
  obtain ⟨C, hC, h⟩ := airyKernel_negative_diag_estimate
  obtain ⟨D, hD, h'⟩ := ai_mul_aiPrime_bounded_negative
  refine ⟨2 * C / 3 + D / 3, by positivity, fun {μ} hμ t x hx => ?_⟩
  have hx' : 0 < x := zero_lt_one.trans_le hx
  rw [airyCountAbove_mean hμ t, integral_Ioi_airyKernel_diag, rpow_three_halves_eq_mul_sqrt hx']
  have hm :
      -(2 * -x * airyKernel (-x) (-x) + ai (-x) * aiPrime (-x)) / 3 -
          2 / (3 * Real.pi) * (x * Real.sqrt x) =
        (2 * x / 3) * (airyKernel (-x) (-x) - Real.sqrt x / Real.pi) -
          (ai (-x) * aiPrime (-x)) / 3 := by
    ring
  rw [hm]
  calc
    _ ≤ |(2 * x / 3) * (airyKernel (-x) (-x) - Real.sqrt x / Real.pi)| +
        |(ai (-x) * aiPrime (-x)) / 3| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le ((2 * x / 3) * (airyKernel (-x) (-x) - Real.sqrt x / Real.pi)) 0
          ((ai (-x) * aiPrime (-x)) / 3)
    _ ≤ (2 * x / 3) * (C / x) + D / 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * x / 3),
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      gcongr
      exacts [h x hx, h' x hx]
    _ = _ := by field_simp

end

end AggarwalHuang
