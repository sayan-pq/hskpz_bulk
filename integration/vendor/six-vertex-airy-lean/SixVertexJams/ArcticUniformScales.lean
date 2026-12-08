import SixVertexJams.ArcticProbeScales

namespace SixVertexJams.Probe

open Set Filter Spectral
open scoped Topology

noncomputable section

/-- On a compact positive tilt interval, both arctic scales are small
relative to the side length, and the vertical scale is small relative
to the time scale. -/
theorem eventually_arctic_small_scales (P : Parameters) {u₀ u₁ e : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      probeTimeScale P n u / (n + 1 : ℝ) < e ∧
      probeVerticalScale P n u / (n + 1 : ℝ) < e ∧
      probeVerticalScale P n u / probeTimeScale P n u < e ∧
      1 ≤ probeVerticalScale P n u ∧ 1 ≤ probeTimeScale P n u := by
  let I := Icc u₀ u₁
  let τ := arcticTimeScale P
  let χ := arcticPhaseScale P
  have hτC : ContinuousOn τ I := fun _ hu =>
    (continuousAt_arcticTimeScale P (hu₀.trans_le hu.1)).continuousWithinAt
  have hχC : ContinuousOn χ I := fun _ hu =>
    (continuousAt_arcticPhaseScale P (hu₀.trans_le hu.1)).continuousWithinAt
  obtain ⟨tl, htl, htlm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hτC
  obtain ⟨th, hth, hthm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU) hτC
  obtain ⟨cl, hcl, hclm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hχC
  obtain ⟨ch, hch, hchm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hU) hχC
  have htl₀ := arcticTimeScale_pos P (hu₀.trans_le htl.1)
  have hth₀ := arcticTimeScale_pos P (hu₀.trans_le hth.1)
  have hcl₀ := arcticPhaseScale_pos P (hu₀.trans_le hcl.1)
  have hch₀ := arcticPhaseScale_pos P (hu₀.trans_le hch.1)
  let N (n : ℕ) := (n + 1 : ℝ)
  have hN : Tendsto N atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have h0 : Tendsto (fun n => τ th * (N n) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN).const_mul (τ th)
  have h1 : Tendsto (fun n => χ ch * (N n) ^ (-(2 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hN).const_mul (χ ch)
  have h2 : Tendsto (fun n => (χ ch / τ tl) * (N n) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN).const_mul (χ ch / τ tl)
  have h3 : Tendsto (fun n => χ cl * (N n) ^ (1 / 3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN).const_mul_atTop hcl₀
  have h4 : Tendsto (fun n => τ tl * (N n) ^ (2 / 3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hN).const_mul_atTop htl₀
  filter_upwards [h0.eventually_lt_const he, h1.eventually_lt_const he, h2.eventually_lt_const he,
    h3.eventually_ge_atTop 1, h4.eventually_ge_atTop 1] with n g0 g1 g2 g3 g4
  intro u hu
  have hτ := arcticTimeScale_pos P (hu₀.trans_le hu.1)
  have hχ := arcticPhaseScale_pos P (hu₀.trans_le hu.1)
  have hN₀ : 0 < N n := by dsimp [N]; positivity
  simp only [probeTimeScale, probeVerticalScale, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change τ u * N n ^ (2 / 3 : ℝ) / N n < e
    have hPow := Real.rpow_sub hN₀ (2 / 3) 1
    rw [Real.rpow_one, show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num] at hPow
    rw [mul_div_assoc, ← hPow]
    exact (mul_le_mul_of_nonneg_right (hthm hu) (Real.rpow_nonneg hN₀.le _)).trans_lt g0
  · change χ u * N n ^ (1 / 3 : ℝ) / N n < e
    have hPow := Real.rpow_sub hN₀ (1 / 3) 1
    rw [Real.rpow_one, show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num] at hPow
    rw [mul_div_assoc, ← hPow]
    exact (mul_le_mul_of_nonneg_right (hchm hu) (Real.rpow_nonneg hN₀.le _)).trans_lt g1
  · change (χ u * N n ^ (1 / 3 : ℝ)) / (τ u * N n ^ (2 / 3 : ℝ)) < e
    rw [mul_div_mul_comm, ← Real.rpow_sub hN₀, show (1 / 3 : ℝ) - 2 / 3 = -(1 / 3) by norm_num]
    exact (mul_le_mul_of_nonneg_right (div_le_div₀ hch₀.le (hchm hu) htl₀ (htlm hu))
      (Real.rpow_nonneg hN₀.le _)).trans_lt g2
  · exact g3.trans (mul_le_mul_of_nonneg_right (hclm hu) (Real.rpow_nonneg hN₀.le _))
  · exact g4.trans (mul_le_mul_of_nonneg_right (htlm hu) (Real.rpow_nonneg hN₀.le _))

end

end SixVertexJams.Probe
