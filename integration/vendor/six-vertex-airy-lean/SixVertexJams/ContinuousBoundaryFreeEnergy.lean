import SixVertexJams.CurveDerivative
import SixVertexJams.ReferenceComparison

/-!
# Boundary free energy in the continuous regimes

The verified reference estimates specialize the exact finite partition
identity to (3.12) in regimes D and C.
-/

open Filter Set SixVertexJams.Spectral SixVertexJams.Spectral.Reference
open scoped Topology

namespace SixVertexJams.BoundaryTransform

noncomputable section

/-- The real continuous reference kernel, independent of the degree. -/
def continuousKReal (P : Parameters) (_ : ℕ) (ξ : ℝ) : ℝ :=
  (continuousKernel P (ξ : ℂ)).re

theorem continuousH_ofReal (P : Parameters) (x : ℝ) :
    continuousH P (x : ℂ) = (continuousHReal P x : ℂ) := by
  unfold continuousH continuousHReal
  push_cast
  rfl

theorem continuousKReal_eq_inv_H (P : Parameters) (n : ℕ) (x : ℝ) :
    continuousKReal P n x = (continuousHReal P (P.gammaPlus + x))⁻¹ := by
  rw [continuousKReal, continuousKernel_eq_inv_H, ← Complex.ofReal_add, continuousH_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re]

private theorem continuousKernel_castReal (P : Parameters) (n : ℕ) (x : ℝ) :
    (continuousKReal P n x : ℂ) = continuousKernel P (x : ℂ) := by
  rw [continuousKReal, continuousKernel_ofReal, Complex.ofReal_re]

private theorem realContinuousNorm_eq_referenceNormValue (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) :
    realContinuousNorm P n = referenceNormValue P (continuousHReal P) (continuousKReal P) n := by
  apply Complex.ofReal_injective
  rw [realContinuousNorm_cast P h, continuousNorm, continuousScale, referenceNormValue]
  push_cast
  rw [← continuousH_ofReal, continuousKernel_castReal, Nat.mul_comm 2 n, pow_mul, div_pow]
  apply div_mul_eq_mul_div

private theorem realContinuousLaplace_eq_referenceLaplaceValue (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    realPolynomialLaplace P (continuousOrthogonalPolynomial P n) ξ =
      referenceLaplaceValue P (continuousHReal P) (continuousKReal P) n ξ := by
  apply Complex.ofReal_injective
  rw [realPolynomialLaplace_cast, polynomialLaplace_continuousOrthogonalPolynomial P h n hξ,
    continuousLaplace, continuousScale, continuousPhi, referenceLaplaceValue]
  push_cast
  rw [← continuousH_ofReal, ← continuousH_ofReal, ← continuousH_ofReal,
    Complex.ofReal_add, continuousKernel_castReal]
  ring

private theorem continuous_H_at_positive_shift (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    0 < continuousHReal P P.gammaPlus ∧ 0 < continuousHReal P ξ ∧
      0 < continuousHReal P (P.gammaPlus + ξ) :=
  ⟨continuousHReal_pos P ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩,
    continuousHReal_pos P ⟨hξ.1, by linarith [hξ.2, P.gammaPlus_pos]⟩,
    continuousHReal_pos P ⟨add_pos P.gammaPlus_pos hξ.1, by linarith [hξ.2]⟩⟩

private theorem continuous_K_theta_one (P : Parameters) (n : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    continuousKReal P n 0 ≠ 0 ∧ continuousKReal P n ξ ≠ 0 ∧
      continuousKReal P n ξ / continuousKReal P n 0 =
        continuousHReal P P.gammaPlus / continuousHReal P (P.gammaPlus + ξ) * 1 := by
  obtain ⟨hG, _, hH⟩ := continuous_H_at_positive_shift P hξ
  simp only [continuousKReal_eq_inv_H, add_zero, mul_one]
  exact ⟨inv_ne_zero hG.ne', inv_ne_zero hH.ne', inv_div_inv _ _⟩

private theorem compact_reference_estimates_at_tilts (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hPos : I ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ u ∈ I,
      let ξ := P.inverse u
      |FramedHankel.monicOrthogonalNorm P n / referenceNormValue P (continuousHReal P)
        (continuousKReal P) n - 1| ≤ C / (n : ℝ) ∧
      |Inhomogeneous.orthogonalLaplace P n ξ / referenceLaplaceValue P (continuousHReal P)
        (continuousKReal P) n ξ - 1| ≤ C / (n : ℝ) := by
  let S := P.inverse '' I
  have hS : IsCompact S := hI.image_of_continuousOn (fun u hu =>
    (P.continuousAt_inverse (hPos hu)).continuousWithinAt)
  have hSub : S ⊆ Ioo 0 P.gammaMinus := by
    rintro ξ ⟨u, hu, rfl⟩
    exact P.inverse_mem_open (hPos hu)
  obtain ⟨C, hC, hBound⟩ := continuous_reference_comparison P h S hS hSub
  refine ⟨C, hC, fun n hn u hu => ?_⟩
  dsimp only
  have hξ : P.inverse u ∈ Ioo 0 P.gammaMinus := P.inverse_mem_open (hPos hu)
  have hStrip : P.inverse u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  obtain ⟨hnorm, hlap⟩ := hBound n hn
  rw [← realContinuousNorm_eq_referenceNormValue P h n,
    ← realContinuousLaplace_eq_referenceLaplaceValue P h n hStrip]
  exact ⟨hnorm, hlap _ (mem_image_of_mem P.inverse hu)⟩

private theorem prefactor_pos (P : Parameters) (H : ℝ → ℝ)
    (hH : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    0 < boundaryGrowthPrefactor P H ξ := by
  have hStrip : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  exact mul_pos (div_pos (P.bAt_pos hStrip) P.b_pos)
    (div_pos (Inhomogeneous.sine_positive_shift P hξ)
      (hH ξ ⟨hξ.1, by linarith [hξ.2, P.gammaPlus_pos]⟩))

private theorem prefactor_continuousAt (P : Parameters) (H : ℝ → ℝ)
    (hCont : Continuous H) (hH : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    ContinuousAt (boundaryGrowthPrefactor P H) ξ := by
  have hB : Continuous P.bAt :=
    (Inhomogeneous.continuous_spectralSine P.regime).comp (continuous_const.add continuous_id)
  unfold boundaryGrowthPrefactor
  exact (hB.continuousAt.div_const P.b).mul
    ((Inhomogeneous.continuous_spectralSine P.regime).continuousAt.div hCont.continuousAt
      (hH ξ ⟨hξ.1, by linarith [hξ.2, P.gammaPlus_pos]⟩).ne')

theorem boundaryGrowthPrefactor_bounds_at_compact_tilts (P : Parameters) (H : ℝ → ℝ)
    (hCont : Continuous H) (hH : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x) (I : Set ℝ)
    (hI : IsCompact I) (hPos : I ⊆ Ioi (0 : ℝ)) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ u ∈ I,
      lo ≤ boundaryGrowthPrefactor P H (P.inverse u) ∧
      boundaryGrowthPrefactor P H (P.inverse u) ≤ hi := by
  let J := insert (1 : ℝ) I
  let f := fun u : ℝ => boundaryGrowthPrefactor P H (P.inverse u)
  have hJ : IsCompact J := hI.insert 1
  have hJpos : J ⊆ Ioi (0 : ℝ) := insert_subset (by norm_num : (1 : ℝ) ∈ Ioi 0) hPos
  have hfCont : ContinuousOn f J := by
    intro u hu
    exact ((prefactor_continuousAt P H hCont hH (P.inverse_mem_open (hJpos hu))).comp
      (P.continuousAt_inverse (hJpos hu))).continuousWithinAt
  obtain ⟨u, hu, hMin⟩ := hJ.exists_isMinOn (insert_nonempty _ _) hfCont
  obtain ⟨v, hv, hMax⟩ := hJ.exists_isMaxOn (insert_nonempty _ _) hfCont
  exact ⟨f u, f v, prefactor_pos P H hH (P.inverse_mem_open (hJpos hu)),
    fun t ht => ⟨hMin (mem_insert_of_mem _ ht), hMax (mem_insert_of_mem _ ht)⟩⟩

/-- The relative boundary-moment estimate (3.12) on each compact set of
positive tilts in regimes D and C. -/
theorem continuous_boundaryMoment_asymptotic (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hPos : I ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ∈ I, ∃ e : ℝ,
      |e| ≤ C / (n : ℝ) ∧
      boundaryMoment P.weights n u =
        Real.exp ((n + 1 : ℝ) * boundaryFreeEnergyCandidate P (continuousHReal P) u) *
          boundaryGrowthPrefactor P (continuousHReal P) (P.inverse u) * (1 + e) := by
  obtain ⟨C, hC, hBound⟩ := compact_reference_estimates_at_tilts P h I hI hPos
  refine ⟨4 * C, by positivity, ?_⟩
  have hLim := tendsto_const_div_atTop_nhds_zero_nat C
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hn hSmall u hu
  let ξ := P.inverse u
  have hξ := P.inverse_mem_open (hPos hu)
  have hStrip : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  obtain ⟨hG, hX, hH⟩ := continuous_H_at_positive_shift P hξ
  obtain ⟨hK, hKξ, hTheta⟩ := continuous_K_theta_one P n hξ
  obtain ⟨hNorm, hLap⟩ := hBound n hn u hu
  obtain ⟨e, he, hExact⟩ :=
    boundaryMoment_referenceGrowth_error P (continuousHReal P) (continuousKReal P) n
      hξ hG.ne' hX.ne' hH.ne' hK hKξ hTheta hSmall.le hNorm hLap
  refine ⟨e, ?_, ?_⟩
  · simpa only [mul_div_assoc] using he
  · rw [P.tilt_inverse (hPos hu).le, mul_one] at hExact
    have hBase : 0 < boundaryGrowthBase P (continuousHReal P) ξ :=
      mul_pos (div_pos (P.bAt_pos hStrip) P.b_pos)
        (div_pos (mul_pos hG hX) (mul_pos (Inhomogeneous.sine_positive_shift P hξ) hH))
    rw [hExact, boundaryFreeEnergyCandidate, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hBase, Nat.cast_add, Nat.cast_one, mul_comm (Real.log _)]

/-- Locally uniform convergence to the continuous boundary free energy. -/
theorem tendstoUniformlyOn_continuous_boundaryFreeEnergy (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) (I : Set ℝ) (hI : IsCompact I)
    (hPos : I ⊆ Ioi (0 : ℝ)) :
    TendstoUniformlyOn (fun n => normalizedBoundaryLogMoment P.weights n)
      (boundaryFreeEnergyCandidate P (continuousHReal P)) atTop I := by
  obtain ⟨C, hC, hBound⟩ := compact_reference_estimates_at_tilts P h I hI hPos
  obtain ⟨lo, hi, hLo, hBounds⟩ := boundaryGrowthPrefactor_bounds_at_compact_tilts P
    (continuousHReal P) (by unfold continuousHReal; fun_prop) (fun _ h => continuousHReal_pos P h)
    I hI hPos
  refine tendstoUniformlyOn_boundaryFreeEnergy_of_reference_estimates
    P (continuousHReal P) (continuousKReal P) (fun _ _ => 1) I (fun n => C / (n : ℝ))
    (fun u hu => hPos hu) ?_ (pLo := lo) (pHi := hi) (tLo := 1) (tHi := 1)
    hLo (by norm_num) hBounds ?_ (tendsto_const_div_atTop_nhds_zero_nat C) ?_
  · intro x hx
    exact continuousHReal_pos P ⟨hx.1, by linarith [hx.2]⟩
  · exact .of_forall fun n u hu => by
      obtain ⟨hK, hKξ, hTheta⟩ := continuous_K_theta_one P n (P.inverse_mem_open (hPos hu))
      exact ⟨hK, hKξ, hTheta, le_rfl, le_rfl⟩
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn u hu => hBound n hn u hu

theorem tendsto_continuous_boundaryFreeEnergy (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => normalizedBoundaryLogMoment P.weights n u) atTop
      (𝓝 (boundaryFreeEnergyCandidate P (continuousHReal P) u)) :=
  (tendstoUniformlyOn_continuous_boundaryFreeEnergy P h {u} isCompact_singleton
    (Set.singleton_subset_iff.mpr hu)).tendsto_at (mem_singleton u)

theorem tendsto_continuous_tiltedMean (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => normalizedTiltedMean P.weights n u) atTop
      (𝓝 (deriv (boundaryFreeEnergyCandidate P (continuousHReal P)) u)) := by
  have hD := hasDerivAt_boundaryFreeEnergyCandidate_continuous P hu h
  rw [hD.deriv]
  exact tendsto_normalizedTiltedMean P.weights hu hD (fun _ hv => tendsto_continuous_boundaryFreeEnergy P h hv)

theorem continuous_tiltedMass_deviation_le_exponential (P : Parameters)
    (h : P.regime ≠ .antiferroelectric) {u eps : ℝ} (hu : 0 < u) (hEps : 0 < eps) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      tiltedMass P.weights n u (Finset.univ.filter (fun σ =>
        eps ≤ |bottomExit σ / (n + 1 : ℝ) - deriv (boundaryFreeEnergyCandidate P (continuousHReal P)) u|)) ≤
      2 * Real.exp (-c * (n + 1 : ℝ)) := by
  have hD := hasDerivAt_boundaryFreeEnergyCandidate_continuous P hu h
  rw [hD.deriv]
  exact tiltedMass_deviation_le_exponential P.weights hu hD hEps
    (fun _ hv => tendsto_continuous_boundaryFreeEnergy P h hv)

end

end SixVertexJams.BoundaryTransform
