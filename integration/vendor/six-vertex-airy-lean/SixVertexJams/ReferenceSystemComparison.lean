import SixVertexJams.ReferenceSystemProjections

/-!
# Transfer of quantitative reference-energy estimates

The argument of Proposition 3.7 applies both to the continuous inverse
degree rate and to the antiferroelectric exponential rate.
-/

open MeasureTheory ProbabilityTheory Set Polynomial SixVertexJams.ProjectionComparison
open scoped Polynomial

namespace SixVertexJams.Spectral.Reference.KernelSystem

noncomputable section

variable {P : Parameters} (K : KernelSystem P)

set_option maxHeartbeats 1200000 in
theorem reference_comparison (S : Set ℝ) (hSub : S ⊆ Ioo (0 : ℝ) P.gammaMinus)
    (rate : ℕ → ℝ) (hRate : ∀ n : ℕ, 0 < n → 0 ≤ rate n) (hEnergy : K.EnergyBounds S rate)
    (B : ℝ) (h_B : 1 ≤ B)
    (hKernel : ∀ n : ℕ, ∀ ξ ∈ insert 0 S,
      B⁻¹ ≤ ‖K.kernel n (ξ : ℂ)‖ ∧ ‖K.kernel n (ξ : ℂ)‖ ≤ B)
    (hPhi : ∀ ξ ∈ S, K.phi (ξ : ℂ) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      |FramedHankel.monicOrthogonalNorm P n / K.realNorm n - 1| ≤ C * rate n ∧
      ∀ ξ ∈ S, |orthogonalLaplace P n ξ / K.realLaplace n ξ - 1| ≤ C * rate n := by
  have hSub' : S ⊆ Ioo (-P.gammaPlus) P.gammaMinus := fun ξ hξ =>
    ⟨(neg_neg_of_pos P.gammaPlus_pos).trans (hSub hξ).1, (hSub hξ).2⟩
  obtain ⟨W, hWeight⟩ := densityComparison P
  have hW : 0 < W := zero_lt_one.trans_le hWeight.one_le_const
  have hBpos : 0 < B := zero_lt_one.trans_le h_B
  let C := 2 * W * B ^ 2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun n hn => ?_⟩
  let PN := actualPowerProjection P n
  let RN := K.powerProjection n
  let c := rate n
  have hc : 0 ≤ c := hRate n hn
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
  have hRN : RN.residual = fun x => (K.polynomial n).eval x :=
    K.powerProjection_residual n
  have hPN : PN.residual = fun x => (FramedHankel.monicOrthogonal P n).eval x :=
    actualPowerProjection_residual P n
  let E := errorEnergy (baseMeasure P) (density P) (referenceDensity P) RN.residual
  have hAEnergy :
      PairIntegrable (baseMeasure P) (fun x => |density P x - referenceDensity P x|) RN.residual RN.residual ∧
        E ≤ c * K.realNorm n := by
    dsimp only [E, c]
    rw [hRN]
    exact (hEnergy n hn).1
  have hNormW : weightedPair (baseMeasure P) (density P) PN.residual PN.residual =
      FramedHankel.monicOrthogonalNorm P n := by
    rw [hPN, weightedPair_momentMeasure, FramedHankel.monicOrthogonalNorm]
    simp only [pow_two]
  have hNormRef : weightedPair (baseMeasure P) (referenceDensity P) RN.residual RN.residual =
      K.realNorm n := by
    rw [hRN, weightedPair_referenceMeasure, realNorm]
    simp only [pow_two]
  have hE0 : 0 ≤ E := integral_nonneg (fun _ => mul_nonneg (mul_self_nonneg _) (abs_nonneg _))
  have hBsq : 1 ≤ B ^ 2 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h_B 2
  constructor
  · have h := abs_remainder_pair_difference_le hWeight hSpace hPower hPower PN RN PN RN
      hMixW hMixRef hAEnergy.1 hAEnergy.1
    rw [hNormW, hNormRef, mul_assoc (2 * W), Real.mul_self_sqrt hE0] at h
    have hDiff : |FramedHankel.monicOrthogonalNorm P n - K.realNorm n| ≤
        (C * rate n) * K.realNorm n := by
      calc
        _ ≤ (2 * W) * (c * K.realNorm n) :=
          h.trans (mul_le_mul_of_nonneg_left hAEnergy.2 (by positivity))
        _ = (2 * W * c) * K.realNorm n := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (K.realNorm_pos n).le
          change 2 * W * c ≤ (2 * W * B ^ 2) * c
          apply mul_le_mul_of_nonneg_right _ hc
          exact le_mul_of_one_le_right (by positivity) hBsq
    have hPos := K.realNorm_pos n
    rw [show FramedHankel.monicOrthogonalNorm P n / K.realNorm n - 1 =
      (FramedHankel.monicOrthogonalNorm P n - K.realNorm n) / K.realNorm n by
        rw [sub_div, div_self hPos.ne'], abs_div, abs_of_pos hPos, div_le_iff₀ hPos]
    exact hDiff
  · intro ξ hξ
    have hξ' := hSub' hξ
    let PE := actualExponentialProjection P n hξ'
    let RE := K.exponentialProjection n hξ'
    let F := errorEnergy (baseMeasure P) (density P) (referenceDensity P) RE.residual
    let t := ‖K.phi (ξ : ℂ)‖
    have hRE : RE.residual = K.exponentialRemainder n ξ :=
      K.exponentialProjection_residual n hξ'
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
        K.realLaplace n ξ := by
      rw [RE.residual_pair_residual_eq_input_left RN hSpace.pairs_ref hInput.pairs_ref
        hPower.pairs_ref hMixER, hRN, weightedPair_referenceMeasure, realLaplace, realPolynomialLaplace]
      simp only [mul_comm (Real.exp _)]
    have hAbs := abs_remainder_pair_difference_le hWeight hSpace hInput hPower PE RE PN RN
      hMixEW hMixER hFEnergy.1 hAEnergy.1
    rw [hLapW, hLapR] at hAbs
    change |orthogonalLaplace P n ξ - K.realLaplace n ξ| ≤
      2 * W * Real.sqrt F * Real.sqrt E at hAbs
    have hPhiSq : Real.sqrt (t ^ (2 * n)) = t ^ n := by
      rw [Nat.mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg (norm_nonneg _) _)]
    have hFBound : Real.sqrt F ≤ Real.sqrt c * t ^ n := by
      have hB := Real.sqrt_le_sqrt hFEnergy.2
      rwa [Real.sqrt_mul hc, hPhiSq] at hB
    have hEBound : Real.sqrt E ≤ Real.sqrt c * Real.sqrt (K.realNorm n) := by
      have hB := Real.sqrt_le_sqrt hAEnergy.2
      rwa [Real.sqrt_mul hc] at hB
    have hScaleNorm : Real.sqrt (K.realNorm n) =
        ‖K.scale n‖ * Real.sqrt (K.kernel n 0).re := by
      rw [K.realNorm_eq_scale_sq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
    have hK0 : (K.kernel n 0).re ≤ B := by
      have h := (hKernel n 0 (mem_insert _ _)).2
      rw [Complex.ofReal_zero] at h
      exact (Complex.re_le_norm _).trans h
    have hKξ := (hKernel n ξ (mem_insert_of_mem _ hξ)).1
    have hB_le_sq : B ≤ B ^ 2 := by nlinarith [mul_nonneg hBpos.le (sub_nonneg.mpr h_B)]
    have hSqrtK0 : Real.sqrt (K.kernel n 0).re ≤ B := by
      simpa only [Real.sqrt_sq hBpos.le] using Real.sqrt_le_sqrt (hK0.trans hB_le_sq)
    have hSqrtRatio : Real.sqrt (K.kernel n 0).re ≤ B ^ 2 * ‖K.kernel n (ξ : ℂ)‖ := by
      calc
        _ ≤ B := hSqrtK0
        _ = B ^ 2 * B⁻¹ := by field_simp [hBpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hKξ (sq_nonneg _)
    let L := K.realLaplace n ξ
    have hDiff : |orthogonalLaplace P n ξ - L| ≤ (C * rate n) * |L| := by
      calc
        _ ≤ (2 * W * (Real.sqrt c * t ^ n)) * (Real.sqrt c * Real.sqrt (K.realNorm n)) :=
          hAbs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hFBound (by positivity)) hEBound
            (Real.sqrt_nonneg _) (by positivity))
        _ = (2 * W * c) * t ^ n * Real.sqrt (K.realNorm n) := by
          rw [show (2 * W * (Real.sqrt c * t ^ n)) *
              (Real.sqrt c * Real.sqrt (K.realNorm n)) =
              2 * W * (Real.sqrt c * Real.sqrt c) * t ^ n * Real.sqrt (K.realNorm n) by ring,
            Real.mul_self_sqrt hc]
        _ ≤ (2 * W * c) * t ^ n *
            (‖K.scale n‖ * (B ^ 2 * ‖K.kernel n (ξ : ℂ)‖)) := by
          rw [hScaleNorm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrtRatio (norm_nonneg _))
            (by positivity)
        _ = _ := by
          unfold L C t
          rw [K.abs_realLaplace n hξ']
          ring
    have hKNe : K.kernel n (ξ : ℂ) ≠ 0 :=
      norm_pos_iff.mp ((inv_pos.mpr hBpos).trans_le hKξ)
    have hL : L ≠ 0 := K.realLaplace_ne_zero n hξ' (hPhi ξ hξ) hKNe
    change |orthogonalLaplace P n ξ / L - 1| ≤ _
    rw [show orthogonalLaplace P n ξ / L - 1 = (orthogonalLaplace P n ξ - L) / L by
      rw [sub_div, div_self hL], abs_div, div_le_iff₀ (abs_pos.mpr hL)]
    exact hDiff

end

end SixVertexJams.Spectral.Reference.KernelSystem
