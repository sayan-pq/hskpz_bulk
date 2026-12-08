import SixVertexJams.PolynomialProjections

/-!
# Continuous comparison of the orthogonal polynomial norms and transforms

Proposition 3.7 on compact positive real tilts in the disordered and
critical regimes.
-/

open MeasureTheory ProbabilityTheory Set Polynomial SixVertexJams.ProjectionComparison
open scoped Polynomial

namespace SixVertexJams.Spectral.Reference

noncomputable section

private theorem continuousPhi_ne_zero_pos (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    continuousPhi P (ξ : ℂ) ≠ 0 := by
  have hstrip : (ξ : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  unfold continuousPhi
  apply div_ne_zero _ (continuousH_gammaPlus_add_ne_zero P hstrip)
  apply continuousH_ne_zero
  exact ⟨hξ.1, by simpa only [Complex.ofReal_re] using (hξ.2.trans
    (lt_add_of_pos_right P.gammaMinus P.gammaPlus_pos))⟩

theorem realReferenceLaplace_ne_zero_pos (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    realPolynomialLaplace P (continuousOrthogonalPolynomial P n) ξ ≠ 0 := by
  have hstrip : (ξ : ℂ).re ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  intro hZero
  have hL := realPolynomialLaplace_cast P (continuousOrthogonalPolynomial P n) ξ
  rw [hZero, Complex.ofReal_zero, polynomialLaplace_continuousOrthogonalPolynomial P h n hstrip] at hL
  have hn : continuousLaplace P n ξ ≠ 0 := mul_ne_zero
    (mul_ne_zero (continuousScale_ne_zero P n) (pow_ne_zero n (continuousPhi_ne_zero_pos P hξ)))
    (continuousKernel_ne_zero P hstrip)
  exact hn hL.symm

private theorem abs_realReferenceLaplace (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hK : 0 ≤ (continuousKernel P (ξ : ℂ)).re) :
    |realPolynomialLaplace P (continuousOrthogonalPolynomial P n) ξ| =
      ‖continuousScale P n‖ * ‖continuousPhi P (ξ : ℂ)‖ ^ n * (continuousKernel P (ξ : ℂ)).re := by
  have hL := congrArg norm (realPolynomialLaplace_cast P (continuousOrthogonalPolynomial P n) ξ)
  rw [polynomialLaplace_continuousOrthogonalPolynomial P h n hξ] at hL
  have hk : ‖continuousKernel P (ξ : ℂ)‖ = (continuousKernel P (ξ : ℂ)).re := by
    rw [continuousKernel_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rw [continuousKernel_ofReal, Complex.ofReal_re] at hK
    exact abs_of_nonneg hK
  simpa only [Complex.norm_real, Real.norm_eq_abs, continuousLaplace, norm_mul, norm_pow, hk] using hL

set_option maxHeartbeats 1200000 in
/-- Relative norm and Laplace-transform errors of order `1/n`, uniformly
on each compact set of positive tilts, as in Proposition 3.7. -/
theorem continuous_reference_comparison (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    (S : Set ℝ) (hS : IsCompact S) (hSub : S ⊆ Ioo (0 : ℝ) P.gammaMinus) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      |FramedHankel.monicOrthogonalNorm P n / realContinuousNorm P n - 1| ≤ C / (n : ℝ) ∧
      ∀ ξ ∈ S,
        |orthogonalLaplace P n ξ / realPolynomialLaplace P (continuousOrthogonalPolynomial P n) ξ - 1| ≤
          C / (n : ℝ) := by
  have hSub' : S ⊆ Ioo (-P.gammaPlus) P.gammaMinus := fun ξ hξ =>
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans (hSub hξ).1, (hSub hξ).2⟩
  obtain ⟨W, hWeight⟩ := densityComparison P
  have hW : 0 < W := zero_lt_one.trans_le hWeight.one_le_const
  obtain ⟨A, h_A, hEnergy⟩ := continuous_referenceEnergy_bounds P h S hS hSub'
  obtain ⟨B, h_B, hKernel⟩ := continuousKernel_uniform_real P S hS hSub'
  have hBpos : 0 < B := zero_lt_one.trans_le h_B
  let C := 2 * W * A * B ^ 2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun n hn => ?_⟩
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let PN := actualPowerProjection P n
  let RN := continuousPowerProjection P h n
  let c := A / (n : ℝ)
  have hc : 0 < c := div_pos h_A hnR
  have hSpace := polynomialSpace_momentSpace P n
  have hPower := polynomialSpace_power_input P n n
  have hMixW : PairIntegrable (baseMeasure P) (density P) (fun x => x ^ n) (fun x => x ^ n) :=
    (pairIntegrable_momentMeasure P _ _).mpr (FramedHankel.integrable_power_product P n n)
  have h0 : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩
  have hMixRef : PairIntegrable (baseMeasure P) (referenceDensity P)
      (fun x => x ^ n) (fun x => x ^ n) := by
    apply (pairIntegrable_referenceMeasure P _ _).mpr
    simpa only [id_eq, pow_add, zero_mul, Real.exp_zero, mul_one] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (mem_interior_integrableExpSet_referenceMeasure P h0) (n + n)
  have hRN : RN.residual = fun x => (continuousOrthogonalPolynomial P n).eval x :=
    continuousPowerProjection_residual P h n
  have hPN : PN.residual = fun x => (FramedHankel.monicOrthogonal P n).eval x :=
    actualPowerProjection_residual P n
  let E := errorEnergy (baseMeasure P) (density P) (referenceDensity P) RN.residual
  have hAEnergy :
      PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) RN.residual RN.residual ∧
        E ≤ c * realContinuousNorm P n := by
    dsimp only [E, c]
    rw [hRN]
    exact (hEnergy n hn).1
  have hNormW : weightedPair (baseMeasure P) (density P) PN.residual PN.residual =
      FramedHankel.monicOrthogonalNorm P n := by
    rw [hPN, weightedPair_momentMeasure, FramedHankel.monicOrthogonalNorm]
    simp only [pow_two]
  have hNormRef : weightedPair (baseMeasure P) (referenceDensity P) RN.residual RN.residual =
      realContinuousNorm P n := by
    rw [hRN, weightedPair_referenceMeasure, realContinuousNorm]
    simp only [pow_two]
  have hE0 : 0 ≤ E := integral_nonneg (fun _ => mul_nonneg (mul_self_nonneg _) (abs_nonneg _))
  have hBsq : 1 ≤ B ^ 2 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h_B 2
  constructor
  · have h := abs_remainder_pair_difference_le hWeight hSpace hPower hPower PN RN PN RN
      hMixW hMixRef hAEnergy.1 hAEnergy.1
    rw [hNormW, hNormRef, mul_assoc (2 * W), Real.mul_self_sqrt hE0] at h
    have hDiff : |FramedHankel.monicOrthogonalNorm P n - realContinuousNorm P n| ≤
        (C / (n : ℝ)) * realContinuousNorm P n := by
      calc
        _ ≤ (2 * W) * (c * realContinuousNorm P n) :=
          h.trans (mul_le_mul_of_nonneg_left hAEnergy.2 (by positivity))
        _ = ((2 * W * A) / (n : ℝ)) * realContinuousNorm P n := by unfold c; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (realContinuousNorm_pos P ‹_› n).le
          apply div_le_div_of_nonneg_right _ hnR.le
          exact le_mul_of_one_le_right (by positivity) hBsq
    have hPos := realContinuousNorm_pos P ‹_› n
    rw [show FramedHankel.monicOrthogonalNorm P n / realContinuousNorm P n - 1 =
      (FramedHankel.monicOrthogonalNorm P n - realContinuousNorm P n) / realContinuousNorm P n by
        rw [sub_div, div_self hPos.ne'], abs_div, abs_of_pos hPos, div_le_iff₀ hPos]
    exact hDiff
  · intro ξ hξ
    have hξ' := hSub' hξ
    let PE := actualExponentialProjection P n hξ'
    let RE := continuousExponentialProjection P h n hξ'
    let F := errorEnergy (baseMeasure P) (density P) (referenceDensity P) RE.residual
    let t := ‖continuousPhi P (ξ : ℂ)‖
    have hRE : RE.residual = referenceExponentialRemainder P n ξ :=
      continuousExponentialProjection_residual P h n hξ'
    have hFEnergy :
        PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) RE.residual RE.residual ∧
          F ≤ c * t ^ (2 * n) := by
      dsimp only [F, c, t]
      rw [hRE]
      exact (hEnergy n hn).2 ξ (mem_insert_of_mem _ hξ)
    have hInput := polynomialSpace_exp_input P n hξ'
    have hMixEW : PairIntegrable (baseMeasure P) (density P)
        (fun x => Real.exp (ξ * x)) (fun x => x ^ n) := by
      apply (pairIntegrable_momentMeasure P _ _).mpr
      simpa only [id_eq, mul_comm] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (mem_interior_integrableExpSet_momentMeasure P hξ') n
    have hMixER : PairIntegrable (baseMeasure P) (referenceDensity P)
        (fun x => Real.exp (ξ * x)) (fun x => x ^ n) := by
      apply (pairIntegrable_referenceMeasure P _ _).mpr
      simpa only [id_eq, mul_comm] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (mem_interior_integrableExpSet_referenceMeasure P hξ') n
    have hLapW : weightedPair (baseMeasure P) (density P) PE.residual PN.residual =
        orthogonalLaplace P n ξ := by
      rw [PE.residual_pair_residual_eq_input_left PN hSpace.pairs_w hInput.pairs_w
        hPower.pairs_w hMixEW, hPN, weightedPair_momentMeasure, orthogonalLaplace]
      simp only [mul_comm (Real.exp _)]
    have hLapR : weightedPair (baseMeasure P) (referenceDensity P) RE.residual RN.residual =
        realPolynomialLaplace P (continuousOrthogonalPolynomial P n) ξ := by
      rw [RE.residual_pair_residual_eq_input_left RN hSpace.pairs_ref hInput.pairs_ref
        hPower.pairs_ref hMixER, hRN, weightedPair_referenceMeasure, realPolynomialLaplace]
      simp only [mul_comm (Real.exp _)]
    have hAbs := abs_remainder_pair_difference_le hWeight hSpace hInput hPower PE RE PN RN
      hMixEW hMixER hFEnergy.1 hAEnergy.1
    rw [hLapW, hLapR] at hAbs
    change |orthogonalLaplace P n ξ - realPolynomialLaplace P (continuousOrthogonalPolynomial P n) ξ| ≤
      2 * W * Real.sqrt F * Real.sqrt E at hAbs
    have hPhiSq : Real.sqrt (t ^ (2 * n)) = t ^ n := by
      rw [Nat.mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg (norm_nonneg _) _)]
    have hFBound : Real.sqrt F ≤ Real.sqrt c * t ^ n := by
      have hB := Real.sqrt_le_sqrt hFEnergy.2
      rwa [Real.sqrt_mul hc.le, hPhiSq] at hB
    have hEBound : Real.sqrt E ≤ Real.sqrt c * Real.sqrt (realContinuousNorm P n) := by
      have hB := Real.sqrt_le_sqrt hAEnergy.2
      rwa [Real.sqrt_mul hc.le] at hB
    have hScaleNorm : Real.sqrt (realContinuousNorm P n) =
        ‖continuousScale P n‖ * Real.sqrt (continuousKernel P 0).re := by
      rw [realContinuousNorm_eq_scale_sq P h, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
    have hK0 : (continuousKernel P 0).re ≤ B := by
      simpa only [Complex.ofReal_zero] using (hKernel 0 (mem_insert _ _)).2
    have hKξ := (hKernel ξ (mem_insert_of_mem _ hξ)).1
    have hB_le_sq : B ≤ B ^ 2 := by nlinarith [mul_nonneg hBpos.le (sub_nonneg.mpr h_B)]
    have hSqrtK0 : Real.sqrt (continuousKernel P 0).re ≤ B := by
      simpa only [Real.sqrt_sq hBpos.le] using Real.sqrt_le_sqrt (hK0.trans hB_le_sq)
    have hSqrtRatio : Real.sqrt (continuousKernel P 0).re ≤ B ^ 2 * (continuousKernel P (ξ : ℂ)).re := by
      calc
        _ ≤ B := hSqrtK0
        _ = B ^ 2 * B⁻¹ := by field_simp [hBpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hKξ (sq_nonneg _)
    have hLapPos := (inv_pos.mpr hBpos).le.trans hKξ
    let L := realPolynomialLaplace P (continuousOrthogonalPolynomial P n) ξ
    have hDiff : |orthogonalLaplace P n ξ - L| ≤ (C / (n : ℝ)) * |L| := by
      calc
        _ ≤ (2 * W * (Real.sqrt c * t ^ n)) * (Real.sqrt c * Real.sqrt (realContinuousNorm P n)) :=
          hAbs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hFBound (by positivity)) hEBound
            (Real.sqrt_nonneg _) (by positivity))
        _ = ((2 * W * A) / (n : ℝ)) * t ^ n * Real.sqrt (realContinuousNorm P n) := by
          rw [show (2 * W * (Real.sqrt c * t ^ n)) *
              (Real.sqrt c * Real.sqrt (realContinuousNorm P n)) =
              2 * W * (Real.sqrt c * Real.sqrt c) * t ^ n * Real.sqrt (realContinuousNorm P n) by ring,
            Real.mul_self_sqrt hc.le]
          unfold c
          ring
        _ ≤ ((2 * W * A) / (n : ℝ)) * t ^ n *
            (‖continuousScale P n‖ * (B ^ 2 * (continuousKernel P (ξ : ℂ)).re)) := by
          rw [hScaleNorm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrtRatio (norm_nonneg _))
            (by positivity)
        _ = _ := by
          unfold L C t
          rw [abs_realReferenceLaplace P h n hξ' hLapPos]
          ring
    have hL : L ≠ 0 := realReferenceLaplace_ne_zero_pos P h n (hSub hξ)
    change |orthogonalLaplace P n ξ / L - 1| ≤ _
    rw [show orthogonalLaplace P n ξ / L - 1 = (orthogonalLaplace P n ξ - L) / L by
      rw [sub_div, div_self hL], abs_div, div_le_iff₀ (abs_pos.mpr hL)]
    exact hDiff

end

end SixVertexJams.Spectral.Reference
