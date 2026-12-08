import SixVertexJams.ContinuousBoundaryFreeEnergy
import SixVertexJams.ReferenceAFComparison

/-!
# Antiferroelectric boundary free energy

The exact theta prefactor and the quantitative comparison yield (3.12)
in regime AF, including the tilted-law consequences.
-/

open Filter Set SixVertexJams.Spectral SixVertexJams.Spectral.Reference
open scoped Topology

namespace SixVertexJams.BoundaryTransform

noncomputable section

def afHReal (P : Parameters) (ξ : ℝ) : ℝ := (afH P (ξ : ℂ)).re

def afKReal (P : Parameters) (n : ℕ) (ξ : ℝ) : ℝ := (afK P n (ξ : ℂ)).re

def afThetaReal (P : Parameters) (n : ℕ) (ξ : ℝ) : ℝ := (afTheta P n (ξ : ℂ)).re

theorem afHReal_pos (P : Parameters) {x : ℝ}
    (hx : x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus)) : 0 < afHReal P x := by
  rw [← two_mul_gamma P] at hx
  exact afH_real_pos P hx

theorem analyticAt_afHReal (P : Parameters) (x : ℝ) :
    AnalyticAt ℝ (afHReal P) x :=
  ((differentiable_afH P).analyticAt (x : ℂ)).re_ofReal

theorem continuous_afHReal (P : Parameters) : Continuous (afHReal P) :=
  continuous_iff_continuousAt.mpr fun x => (analyticAt_afHReal P x).continuousAt

theorem afHReal_hasDerivAt_zero (P : Parameters) :
    HasDerivAt (afHReal P) 1 0 := by
  simpa only [afHReal, Complex.ofReal_zero, Complex.one_re] using!
    (show HasDerivAt (afH P) 1 ((0 : ℝ) : ℂ) by exact afH_hasDerivAt_zero P).real_of_complex

theorem afThetaReal_eq_ratio (P : Parameters) (n : ℕ) (ξ : ℝ) :
    afThetaReal P n ξ =
      (thetaFourProduct P ((((n : ℝ) * P.gammaPlus + ξ) : ℝ) : ℂ)).re /
        (thetaFourProduct P ((((n : ℝ) * P.gammaPlus) : ℝ) : ℂ)).re := by
  let T (x : ℝ) := (thetaFourProduct P (x : ℂ)).re
  have hT (x : ℝ) : (T x : ℂ) = thetaFourProduct P (x : ℂ) := by
    unfold T
    rw [thetaFourProduct_real, Complex.ofReal_re]
  have hA : (n : ℂ) * (P.gammaPlus : ℂ) + (ξ : ℂ) =
      (((n : ℝ) * P.gammaPlus + ξ : ℝ) : ℂ) := by push_cast; rfl
  have hB : (n : ℂ) * (P.gammaPlus : ℂ) =
      (((n : ℝ) * P.gammaPlus : ℝ) : ℂ) := by push_cast; rfl
  rw [afThetaReal, afTheta, hA, hB, ← hT ((n : ℝ) * P.gammaPlus + ξ),
    ← hT ((n : ℝ) * P.gammaPlus), ← Complex.ofReal_div, Complex.ofReal_re]
  rfl

theorem afThetaReal_uniform_bounds (P : Parameters) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ n : ℕ, ∀ ξ : ℝ, lo ≤ afThetaReal P n ξ ∧ afThetaReal P n ξ ≤ hi := by
  obtain ⟨m, M, hm, hM, hBounds⟩ := exists_thetaFourProduct_norm_bounds P
  have hT (x : ℝ) : ‖thetaFourProduct P (x : ℂ)‖ = (thetaFourProduct P (x : ℂ)).re := by
    have hp := (thetaFourProduct_real_pos P x).le
    rw [thetaFourProduct_real, Complex.ofReal_re] at hp
    rw [thetaFourProduct_real, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_nonneg hp]
  simp_rw [hT] at hBounds
  refine ⟨m / M, M / m, div_pos hm hM, fun n ξ => ?_⟩
  rw [afThetaReal_eq_ratio]
  have hDen := (hBounds ((n : ℝ) * P.gammaPlus)).1
  have hDen' := (hBounds ((n : ℝ) * P.gammaPlus)).2
  have hNum := (hBounds ((n : ℝ) * P.gammaPlus + ξ)).1
  have hNum' := (hBounds ((n : ℝ) * P.gammaPlus + ξ)).2
  exact ⟨(div_le_div_of_nonneg_left hm.le (hm.trans_le hDen) hDen').trans
      (div_le_div_of_nonneg_right hNum (hm.trans_le hDen).le),
    (div_le_div_of_nonneg_right hNum' (hm.trans_le hDen).le).trans
      (div_le_div_of_nonneg_left hM.le hm hDen)⟩

theorem afThetaReal_uniform_sub_one_le (P : Parameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ξ : ℝ), |afThetaReal P n ξ - 1| ≤ C * |ξ| := by
  obtain ⟨C, hC, hBound⟩ := exists_afTheta_norm_sub_one_le P
  refine ⟨C, hC, fun n ξ => ?_⟩
  have h : |(afTheta P n (ξ : ℂ) - 1).re| ≤ ‖afTheta P n (ξ : ℂ) - 1‖ := Complex.abs_re_le_norm _
  exact (by simpa only [Complex.sub_re, Complex.one_re, afThetaReal] using h :
    |afThetaReal P n ξ - 1| ≤ _).trans (hBound n ξ)

private theorem af_H_at_positive_shift (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    0 < afHReal P P.gammaPlus ∧ 0 < afHReal P ξ ∧ 0 < afHReal P (P.gammaPlus + ξ) :=
  ⟨afHReal_pos P ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩,
    afHReal_pos P ⟨hξ.1, by linarith [hξ.2, P.gammaPlus_pos]⟩,
    afHReal_pos P ⟨add_pos P.gammaPlus_pos hξ.1, by linarith [hξ.2]⟩⟩

theorem afKReal_theta_ratio (P : Parameters) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    afKReal P n 0 ≠ 0 ∧ afKReal P n ξ ≠ 0 ∧
      afKReal P n ξ / afKReal P n 0 =
        afHReal P P.gammaPlus / afHReal P (P.gammaPlus + ξ) * afThetaReal P (n + 1) ξ := by
  have hStrip : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  refine ⟨(afK_ofReal_pos P n (zero_mem_real_strip P)).ne', (afK_ofReal_pos P n hStrip).ne', ?_⟩
  obtain ⟨hG, _, hH⟩ := af_H_at_positive_shift P hξ
  have hT0 := (thetaFourProduct_real_pos P ((n : ℝ) * P.gammaPlus)).ne'
  have hT1 := (thetaFourProduct_real_pos P (((n : ℝ) + 1) * P.gammaPlus)).ne'
  have hGn : (afH P (P.gammaPlus : ℂ)).re ≠ 0 := hG.ne'
  have hHn : (afH P ((P.gammaPlus + ξ : ℝ) : ℂ)).re ≠ 0 := hH.ne'
  rw [afKReal, afKReal, afK_re_ofReal, afK_re_ofReal, afThetaReal_eq_ratio]
  simp only [add_zero, Nat.cast_add, Nat.cast_one, afHReal]
  field_simp [hGn, hHn, hT0, hT1]

theorem af_realNorm_eq_referenceNormValue (P : Parameters) (h : P.regime = .antiferroelectric)
    (n : ℕ) :
    (afKernelSystem P h).realNorm n = referenceNormValue P (afHReal P) (afKReal P) n := by
  apply Complex.ofReal_injective
  rw [(afKernelSystem P h).realNorm_cast, KernelSystem.norm, afKernelSystem_scale P h n,
    referenceNormValue]
  push_cast
  change ((n.factorial : ℂ) / (afH P (P.gammaPlus : ℂ)) ^ n) ^ 2 * afK P n 0 = _
  rw [afHReal, afH_ofReal_re, afKReal, afK_cast_re, Complex.ofReal_zero,
    Nat.mul_comm 2 n, pow_mul, div_pow, div_mul_eq_mul_div]

theorem af_realLaplace_eq_referenceLaplaceValue (P : Parameters) (h : P.regime = .antiferroelectric)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    (afKernelSystem P h).realLaplace n ξ =
      referenceLaplaceValue P (afHReal P) (afKReal P) n ξ := by
  apply Complex.ofReal_injective
  rw [(afKernelSystem P h).realLaplace_cast n hξ, KernelSystem.laplace, afKernelSystem_scale P h n,
    referenceLaplaceValue]
  push_cast
  change (n.factorial : ℂ) / (afH P (P.gammaPlus : ℂ)) ^ n *
    (afPhi P (ξ : ℂ)) ^ n * afK P n (ξ : ℂ) = _
  simp only [afHReal, afH_ofReal_re, afKReal, afK_cast_re]
  rw [afPhi, Complex.ofReal_add]
  ring

private theorem compact_af_reference_comparison_of_energy (P : Parameters)
    (h : P.regime = .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hPos : I ⊆ Ioi (0 : ℝ))
    (rate : ℕ → ℝ) (hRate : ∀ n : ℕ, 0 < n → 0 ≤ rate n)
    (hEnergy : (afKernelSystem P h).EnergyBounds (P.inverse '' I) rate) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ u ∈ I,
      let ξ := P.inverse u
      |FramedHankel.monicOrthogonalNorm P n / referenceNormValue P (afHReal P) (afKReal P) n - 1| ≤
        C * rate n ∧
      |Inhomogeneous.orthogonalLaplace P n ξ / referenceLaplaceValue P (afHReal P) (afKReal P) n ξ - 1| ≤
        C * rate n := by
  let S := P.inverse '' I
  have hS : IsCompact S := hI.image_of_continuousOn (fun u hu =>
    (P.continuousAt_inverse (hPos hu)).continuousWithinAt)
  have hSub : S ⊆ Ioo 0 P.gammaMinus := by
    rintro ξ ⟨u, hu, rfl⟩
    exact P.inverse_mem_open (hPos hu)
  obtain ⟨C, hC, hBound⟩ := af_reference_comparison_of_energy P h S hS hSub rate hRate hEnergy
  refine ⟨C, hC, fun n hn u hu => ?_⟩
  dsimp only
  have hξ := P.inverse_mem_open (hPos hu)
  have hStrip : P.inverse u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  rw [← af_realNorm_eq_referenceNormValue P h n, ← af_realLaplace_eq_referenceLaplaceValue P h n hStrip]
  obtain ⟨hN, hL⟩ := hBound n hn
  exact ⟨hN, hL _ (mem_image_of_mem P.inverse hu)⟩

/-- The antiferroelectric moment asymptotic (3.12) with explicit theta
prefactor, using the rate supplied by the discrepancy estimates. -/
theorem af_boundaryMoment_asymptotic_of_energy (P : Parameters)
    (h : P.regime = .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hPos : I ⊆ Ioi (0 : ℝ))
    (rate : ℕ → ℝ) (hRate : ∀ n : ℕ, 0 < n → 0 ≤ rate n)
    (hDecay : Tendsto rate atTop (𝓝 0)) (hEnergy : (afKernelSystem P h).EnergyBounds (P.inverse '' I) rate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ∈ I, ∃ e : ℝ,
      |e| ≤ C * rate n ∧
      boundaryMoment P.weights n u =
        Real.exp ((n + 1 : ℝ) * boundaryFreeEnergyCandidate P (afHReal P) u) *
          boundaryGrowthPrefactor P (afHReal P) (P.inverse u) *
          afThetaReal P (n + 1) (P.inverse u) * (1 + e) := by
  obtain ⟨C, hC, hBound⟩ := compact_af_reference_comparison_of_energy P h I hI hPos rate hRate hEnergy
  refine ⟨4 * C, by positivity, ?_⟩
  have hLim : Tendsto (fun n => C * rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hn hSmall u hu
  let ξ := P.inverse u
  have hξ := P.inverse_mem_open (hPos hu)
  have hStrip : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  obtain ⟨hG, hX, hH⟩ := af_H_at_positive_shift P hξ
  obtain ⟨hK, hKξ, hTheta⟩ := afKReal_theta_ratio P n hξ
  obtain ⟨hNorm, hLap⟩ := hBound n hn u hu
  obtain ⟨e, he, hExact⟩ :=
    boundaryMoment_referenceGrowth_error P (afHReal P) (afKReal P) n
      hξ hG.ne' hX.ne' hH.ne' hK hKξ hTheta hSmall.le hNorm hLap
  refine ⟨e, by simpa only [mul_assoc] using he, ?_⟩
  rw [P.tilt_inverse (hPos hu).le] at hExact
  have hBase : 0 < boundaryGrowthBase P (afHReal P) ξ :=
    mul_pos (div_pos (P.bAt_pos hStrip) P.b_pos)
      (div_pos (mul_pos hG hX) (mul_pos (Inhomogeneous.sine_positive_shift P hξ) hH))
  rw [hExact, boundaryFreeEnergyCandidate, ← Real.rpow_natCast, Real.rpow_def_of_pos hBase,
    Nat.cast_add, Nat.cast_one, mul_comm (Real.log _)]

/-- Locally uniform convergence at positive tilt to the AF free energy. -/
theorem tendstoUniformlyOn_af_boundaryFreeEnergy_of_energy (P : Parameters)
    (h : P.regime = .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hPos : I ⊆ Ioi (0 : ℝ))
    (rate : ℕ → ℝ) (hRate : ∀ n : ℕ, 0 < n → 0 ≤ rate n)
    (hDecay : Tendsto rate atTop (𝓝 0)) (hEnergy : (afKernelSystem P h).EnergyBounds (P.inverse '' I) rate) :
    TendstoUniformlyOn (fun n => normalizedBoundaryLogMoment P.weights n)
      (boundaryFreeEnergyCandidate P (afHReal P)) atTop I := by
  obtain ⟨C, hC, hBound⟩ := compact_af_reference_comparison_of_energy P h I hI hPos rate hRate hEnergy
  obtain ⟨lo, hi, hLo, hBounds⟩ := boundaryGrowthPrefactor_bounds_at_compact_tilts P
    (afHReal P) (continuous_afHReal P) (fun _ h => afHReal_pos P h) I hI hPos
  obtain ⟨tlo, thi, htlo, htBounds⟩ := afThetaReal_uniform_bounds P
  have hLim : Tendsto (fun n => C * rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul C
  refine tendstoUniformlyOn_boundaryFreeEnergy_of_reference_estimates
    P (afHReal P) (afKReal P) (fun n => afThetaReal P (n + 1)) I (fun n => C * rate n)
    (fun u hu => hPos hu) ?_ (pLo := lo) (pHi := hi) (tLo := tlo) (tHi := thi)
    hLo htlo hBounds ?_ hLim ?_
  · intro x hx
    exact afHReal_pos P ⟨hx.1, by linarith [hx.2]⟩
  · exact .of_forall fun n u hu => by
      obtain ⟨hK, hKξ, hTheta⟩ := afKReal_theta_ratio P n (P.inverse_mem_open (hPos hu))
      exact ⟨hK, hKξ, hTheta, (htBounds (n + 1) _).1, (htBounds (n + 1) _).2⟩
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn u hu => hBound n hn u hu

theorem tendsto_af_boundaryFreeEnergyCandidate_at_zero (P : Parameters) :
    Tendsto (boundaryFreeEnergyCandidate P (afHReal P)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_boundaryFreeEnergyCandidate_at_zero P
  · simp only [afHReal, Complex.ofReal_zero, afH_zero, Complex.zero_re]
  · exact afHReal_hasDerivAt_zero P
  · exact (afHReal_pos P ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩).ne'
  · exact (continuous_afHReal P).continuousAt

theorem differentiableAt_af_boundaryFreeEnergyCandidate (P : Parameters) {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ (boundaryFreeEnergyCandidate P (afHReal P)) u := by
  let ξ := P.inverse u
  have hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus := P.inverse_mem_open hu
  have hStrip : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  obtain ⟨hG, hX, hH⟩ := af_H_at_positive_shift P hξ
  have hs := Inhomogeneous.sine_positive_shift P hξ
  have hGrowth : 0 < boundaryGrowthBase P (afHReal P) ξ :=
    mul_pos (div_pos (P.bAt_pos hStrip) P.b_pos) (div_pos (mul_pos hG hX) (mul_pos hs hH))
  have hB : DifferentiableAt ℝ P.bAt ξ :=
    (hasDerivAt_sine P.regime (P.gammaPlus + ξ)).differentiableAt.comp ξ
      (differentiableAt_id.const_add _)
  have hS : DifferentiableAt ℝ (sine P.regime) ξ := (hasDerivAt_sine P.regime ξ).differentiableAt
  have hX' : DifferentiableAt ℝ (afHReal P) ξ := (analyticAt_afHReal P ξ).differentiableAt
  have hH' : DifferentiableAt ℝ (fun x => afHReal P (P.gammaPlus + x)) ξ :=
    (analyticAt_afHReal P (P.gammaPlus + ξ)).differentiableAt.comp ξ (differentiableAt_id.const_add _)
  have hBase : DifferentiableAt ℝ (boundaryGrowthBase P (afHReal P)) ξ :=
    (hB.div_const _).mul ((hX'.const_mul _).div (hS.mul hH') (mul_ne_zero hs.ne' hH.ne'))
  have hF := (hBase.log hGrowth.ne').comp u (P.hasDerivAt_inverse hu).differentiableAt
  exact hF

private theorem af_energy_at_inverse_image (P : Parameters) (h : P.regime = .antiferroelectric)
    {I : Set ℝ} (hI : IsCompact I) (hPos : I ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
      (afKernelSystem P h).EnergyBounds (P.inverse '' I) (fun n => C * r ^ (2 * n)) := by
  apply af_energy_bounds P h
    (hI.image_of_continuousOn (fun _ hu => (P.continuousAt_inverse (hPos hu)).continuousWithinAt))
  rintro _ ⟨u, hu, rfl⟩
  exact P.inverse_mem_open (hPos hu)

theorem tendsto_exponential_error_rate (C : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => C * r ^ (2 * n)) atTop (𝓝 0) := by
  have hSq : r ^ 2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hr.2 hr.1.le (by decide : (2 : ℕ) ≠ 0)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hSq).const_mul C
  simpa only [mul_zero, ← pow_mul] using h

/-- Actual AF boundary-moment asymptotic with a uniform exponential error. -/
theorem af_boundaryMoment_asymptotic (P : Parameters)
    (h : P.regime = .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hPos : I ⊆ Ioi (0 : ℝ)) :
    ∃ C > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, ∀ u ∈ I, ∃ e : ℝ,
      |e| ≤ C * r ^ (2 * n) ∧
      boundaryMoment P.weights n u =
        Real.exp ((n + 1 : ℝ) * boundaryFreeEnergyCandidate P (afHReal P) u) *
          boundaryGrowthPrefactor P (afHReal P) (P.inverse u) *
          afThetaReal P (n + 1) (P.inverse u) * (1 + e) := by
  obtain ⟨A, hA, r, hr, hEnergy⟩ := af_energy_at_inverse_image P h hI hPos
  obtain ⟨B, hB, hBound⟩ := af_boundaryMoment_asymptotic_of_energy P h I hI hPos
    (fun n => A * r ^ (2 * n)) (fun _ _ => mul_nonneg hA.le (pow_nonneg hr.1.le _))
    (tendsto_exponential_error_rate A hr) hEnergy
  refine ⟨B * A, mul_pos hB hA, r, hr, ?_⟩
  exact hBound.mono fun n hn u hu => by simpa only [mul_assoc] using hn u hu

theorem tendstoUniformlyOn_af_boundaryFreeEnergy (P : Parameters)
    (h : P.regime = .antiferroelectric) (I : Set ℝ) (hI : IsCompact I) (hPos : I ⊆ Ioi (0 : ℝ)) :
    TendstoUniformlyOn (fun n => normalizedBoundaryLogMoment P.weights n)
      (boundaryFreeEnergyCandidate P (afHReal P)) atTop I := by
  obtain ⟨A, hA, r, hr, hEnergy⟩ := af_energy_at_inverse_image P h hI hPos
  exact tendstoUniformlyOn_af_boundaryFreeEnergy_of_energy P h I hI hPos
    (fun n => A * r ^ (2 * n)) (fun _ _ => mul_nonneg hA.le (pow_nonneg hr.1.le _))
    (tendsto_exponential_error_rate A hr) hEnergy

theorem tendsto_af_boundaryFreeEnergy (P : Parameters)
    (h : P.regime = .antiferroelectric) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => normalizedBoundaryLogMoment P.weights n u) atTop
      (𝓝 (boundaryFreeEnergyCandidate P (afHReal P) u)) :=
  (tendstoUniformlyOn_af_boundaryFreeEnergy P h {u} isCompact_singleton
    (Set.singleton_subset_iff.mpr hu)).tendsto_at (mem_singleton u)

theorem tendsto_af_tiltedMean (P : Parameters) (h : P.regime = .antiferroelectric)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => normalizedTiltedMean P.weights n u) atTop
      (𝓝 (deriv (boundaryFreeEnergyCandidate P (afHReal P)) u)) :=
  tendsto_normalizedTiltedMean P.weights hu (differentiableAt_af_boundaryFreeEnergyCandidate P hu).hasDerivAt
    (fun _ hv => tendsto_af_boundaryFreeEnergy P h hv)

theorem af_tiltedMass_deviation_le_exponential (P : Parameters)
    (h : P.regime = .antiferroelectric) {u eps : ℝ} (hu : 0 < u) (hEps : 0 < eps) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      tiltedMass P.weights n u (Finset.univ.filter (fun σ =>
        eps ≤ |bottomExit σ / (n + 1 : ℝ) - deriv (boundaryFreeEnergyCandidate P (afHReal P)) u|)) ≤
      2 * Real.exp (-c * (n + 1 : ℝ)) :=
  tiltedMass_deviation_le_exponential P.weights hu
    (differentiableAt_af_boundaryFreeEnergyCandidate P hu).hasDerivAt hEps
    (fun _ hv => tendsto_af_boundaryFreeEnergy P h hv)

end

end SixVertexJams.BoundaryTransform
