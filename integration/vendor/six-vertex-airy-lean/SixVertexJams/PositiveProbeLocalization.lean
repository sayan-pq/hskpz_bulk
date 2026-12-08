import SixVertexJams.ProbeWitnessBound
import SixVertexJams.ArcticEnvelopeMoment

/-!
# Localization of the positive continuum-scale probe

The positive pre-anchor tilt makes its drift point away from the
configuration. The two discrete envelopes then control the full
transform and its contribution from outside a compact time window.
-/

namespace SixVertexJams.Probe

open Set Spectral MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

theorem stepLogTransform_add_tangent_nonneg (W : Weights) {u k : ℝ}
    (hu : 0 < u) (hk : 0 ≤ k) : 0 ≤ stepLogTransform W u k + k * stepMean W u := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [stepLogTransform]
  have huk : u < u + k := lt_add_of_pos_right _ hk
  have hPos (t : ℝ) (ht : t ∈ Icc u (u + k)) : 0 < t := hu.trans_le ht.1
  obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_eq_slope (rowFreeEnergy W) (fun v => -stepMean W v) huk
    (fun t ht => (hasDerivAt_rowFreeEnergy W (hPos t ht)).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_rowFreeEnergy W (hPos t (Ioo_subset_Icc_self ht)))
  have ht₀ : 0 < t := hu.trans ht.1
  have hSlope : stepMean W t ≤ stepMean W u :=
    (rowSlope_strictAntiOn (pow_pos (div_pos W.c_pos W.b_pos) 2)).antitoneOn hu ht₀ ht.1.le
  have he := (eq_div_iff (sub_pos.mpr huk).ne').mp hd
  rw [show u + k - u = k by ring] at he
  unfold stepLogTransform
  nlinarith only [he, mul_le_mul_of_nonneg_right hSlope hk.le]

theorem probeNormalizationExponent_nonpos (P : Parameters) {n : ℕ} {u k a : ℝ}
    (hu : 0 < u) (hk : 0 ≤ k) (ha : a ≤ (n + 1 : ℝ) * curveHeightAtTilt P u) :
    probeNormalizationExponent P n u k a ≤ 0 := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [probeNormalizationExponent, arcticPhaseIncrement, stepLogTransform]
  have hPhase := (arcticPhaseIncrement_integral_and_sign P hu (by linarith : 0 < u + k)).2.1 hk
  have hError := mul_nonneg (sub_nonneg.mpr ha) (stepLogTransform_add_tangent_nonneg P.weights hu hk.le)
  change -(n + 1 : ℝ) * arcticPhaseIncrement P u k - _ ≤ 0
  nlinarith only [hError, mul_nonneg (by positivity : 0 ≤ (n + 1 : ℝ)) hPhase.le]

theorem probeScaledDifference_le_parabola (P : Parameters) {n : ℕ} {u k κ : ℝ}
    (hu : 0 < u) (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (a : Fin (n + 1)) (ha₀ : 0 ≤ (n + 1 : ℝ) * curveHeightAtTilt P u - a.val)
    (ha₁ : (n + 1 : ℝ) * curveHeightAtTilt P u - a.val ≤ 1)
    (σ : Configuration (n + 1)) (x : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
    let Y := finiteCenteredSteps P.weights (anchorRowTilt a u k) (fun i (ω : Fin (n + 1) → ℕ) => ω i)
    probeScaledHeight P u Q σ j - probeScaledIncrement P.weights u Q a x j ≤
      arcticEnvelopeHeight P u κ σ + anchoredEnvelope Y (n + 1) a.val (κ / 4) Q x + κ / 2 -
        κ / 2 * (((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) / Q ^ 2) ^ 2 := by
  intro Q Y
  let V := anchoredEnvelope Y (n + 1) a.val (κ / 4) Q x
  let Z := centeredPrefix Y j.val x - centeredPrefix Y a.val x
  let m := (n + 1 : ℝ) * curveHeightAtTilt P u
  let s := ((j.val : ℝ) - a.val) / Q ^ 2
  let t := ((j.val : ℝ) - m) / Q ^ 2
  let d := (m - a.val) / Q ^ 2
  have hQ : 1 ≤ Q := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hX := WindowLowerTail.witnessScaledHeight_le_of_arcticEnvelope P hu σ κ j
  dsimp only at hX
  rw [← WindowLowerTail.probeScaledHeight_eq_witness P σ hu] at hX
  simp only [WindowLowerTail.witnessScaledTime, Nat.cast_add, Nat.cast_one] at hX
  have hV : 0 ≤ V := anchoredEnvelope_nonneg _ _ _ _ _ _
  have hZ : |Z| / Q ≤ V + (κ / 4) * s ^ 2 := by
    have hEq := anchoredEnvelope_tail_event Y (n + 1) a.val (κ / 4) Q hV
    have hnot : x ∉ anchoredDeviationEvent Y (n + 1) a.val (κ / 4) Q V := by
      rw [← hEq]
      change ¬V < V
      exact lt_irrefl V
    have h := show |Z| / Q - (κ / 4) * ((j.val : ℝ) - a.val) ^ 2 / Q ^ 4 ≤ V from
      le_of_not_gt (fun h => hnot ⟨j.val, j.isLt.le, h⟩)
    have he : (κ / 4) * ((j.val : ℝ) - a.val) ^ 2 / Q ^ 4 = (κ / 4) * s ^ 2 := by
      dsimp [s]
      rw [div_pow, ← pow_mul, mul_div_assoc]
    linarith only [h, he]
  have hMean : stepMean P.weights (u + k) ≤ stepMean P.weights u :=
    (rowSlope_strictAntiOn (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2)).antitoneOn hu
      (by linarith : 0 < u + k) (by linarith)
  have hU : -(probeScaledIncrement P.weights u Q a x j) ≤ |Z| / Q := by
    rw [probeScaledIncrement_eq_centered]
    have h := div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (min_le_right (j.val : ℝ) a.val)) (sub_nonpos.mpr hMean)) hQp.le
    have h' : -(Z / Q) ≤ |Z| / Q := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right ((le_abs_self (-Z)).trans_eq (abs_neg Z)) hQp.le
    change -(Z / Q + (min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)) *
      (stepMean P.weights (u + k) - stepMean P.weights u) / Q) ≤ _
    linarith only [h, h']
  have hd : 0 ≤ d ∧ d ≤ 1 :=
    ⟨div_nonneg ha₀ hQ2.le, (div_le_one hQ2).mpr (ha₁.trans (one_le_pow₀ hQ))⟩
  have hShift : s ^ 2 ≤ 2 * t ^ 2 + 2 := by
    have he : s = t + d := by dsimp [s, t, d]; ring
    rw [he]
    have h := (sq_le_sq₀ hd.1 zero_le_one).mpr hd.2
    nlinarith only [sq_nonneg (t - d), h]
  have hShift' := mul_le_mul_of_nonneg_left hShift (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 4))
  change probeScaledHeight P u Q σ j ≤ arcticEnvelopeHeight P u κ σ - κ * t ^ 2 at hX
  change probeScaledHeight P u Q σ j - probeScaledIncrement P.weights u Q a x j ≤
    arcticEnvelopeHeight P u κ σ + V + κ / 2 - (κ / 2) * t ^ 2
  nlinarith only [hX, hU, hZ, hShift']

/-- The full or exterior transform is bounded by the walk envelope moment
times the parabolic penalty for the time window. Times here are in units
of `N^(2/3)` before multiplication by the compact-dependent scale. -/
theorem normalizedProbe_le_parabolic_majorant (P : Parameters) {n : ℕ} {u k κ T : ℝ}
    (hu : 0 < u) (hk : 0 ≤ k) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (a : Fin (n + 1)) (ha₀ : 0 ≤ (n + 1 : ℝ) * curveHeightAtTilt P u - a.val)
    (ha₁ : (n + 1 : ℝ) * curveHeightAtTilt P u - a.val ≤ 1)
    (σ : Configuration (n + 1)) (S : Finset (Fin (n + 1))) (hS : S.Nonempty)
    (hOut : ∀ j ∈ S, T ≤ |((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) /
      ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ 2|) :
    let huk : 0 < u + k := lt_of_lt_of_le hu (le_add_of_nonneg_right hk)
    let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
    let ν := inhomogeneousProbeMeasure P.weights (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)
    let Y := finiteCenteredSteps P.weights (anchorRowTilt a u k) (fun i (ω : Fin (n + 1) → ℕ) => ω i)
    let Z := anchoredEnvelope Y (n + 1) a.val (κ / 4) Q
    ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k)) *
      uncappedMaximumTransform σ P.weights hu k S hS ≤
      ENNReal.ofReal (Real.exp (k * Q * (arcticEnvelopeHeight P u κ σ + κ / 2 - κ / 2 * T ^ 2))) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (k * Q * Z x)) ∂ν := by
  intro huk Q ν Y Z
  let p := k * Q
  let H := arcticEnvelopeHeight P u κ σ + κ / 2 - κ / 2 * T ^ 2
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hp : 0 ≤ p := mul_nonneg hk hQ.le
  have hNorm := probeNormalizationExponent_nonpos P hu hk (sub_nonneg.mp ha₀)
  have hPeak (x : Fin (n + 1) → ℕ) : probeScaledMaximum P u Q σ a S hS x ≤ H + Z x := by
    rw [probeScaledMaximum_eq_sup P u hQ]
    apply Finset.sup'_le
    intro j hj
    have hv := probeScaledDifference_le_parabola P hu hk hκ a ha₀ ha₁ σ x j
    dsimp only at hv
    let t := ((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) / Q ^ 2
    have hSq : T ^ 2 ≤ t ^ 2 := by
      have h := (sq_le_sq₀ hT (abs_nonneg t)).mpr (hOut j hj)
      simpa only [sq_abs] using h
    have hm := mul_le_mul_of_nonneg_left hSq (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 2))
    change probeScaledHeight P u Q σ j - probeScaledIncrement P.weights u Q a x j ≤
      arcticEnvelopeHeight P u κ σ + Z x + κ / 2 - κ / 2 * t ^ 2 at hv
    dsimp only [H]
    linarith only [hv, hm]
  let M (x : Fin (n + 1) → ℕ) := ENNReal.ofReal (Real.exp (p * probeScaledMaximum P u Q σ a S hS x))
  let V (x : Fin (n + 1) → ℕ) := ENNReal.ofReal (Real.exp (p * Z x))
  have hV : Measurable V := measurable_of_countable _
  have hE : ENNReal.ofReal (Real.exp (probeNormalizationExponent P n u k a.val)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr hNorm)
  rw [normalizedUncappedMaximumTransform P σ hu huk hQ a S hS]
  apply (mul_le_mul_right' hE _).trans
  rw [one_mul, ← lintegral_const_mul _ hV]
  refine lintegral_mono fun x => ?_
  change M x ≤ ENNReal.ofReal (Real.exp (p * H)) * V x
  dsimp only [M, V]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hPeak x) hp

/-- Uniform bounds for the full transform and for an exterior window on the
cube-root probe scale. -/
theorem exists_normalizedProbe_window_bound (P : Parameters) (J : Set ℝ)
    (hJ : IsCompact J) (hPos : J ⊆ Ioi 0) {κ r₀ r₁ : ℝ}
    (hκ : 0 < κ) (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) :
    ∃ Q₀ K : ℝ, 1 ≤ Q₀ ∧ 0 < K ∧ ∀ (n : ℕ) (u k T : ℝ) (hu : u ∈ J), u + k ∈ J → 0 ≤ T →
      let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
      Q₀ ≤ Q → r₀ ≤ k * Q → k * Q ≤ r₁ →
      ∀ (σ : Configuration (n + 1)) (a : Fin (n + 1)),
        0 ≤ (n + 1 : ℝ) * curveHeightAtTilt P u - a.val →
        (n + 1 : ℝ) * curveHeightAtTilt P u - a.val ≤ 1 →
        ∀ (S : Finset (Fin (n + 1))) (hS : S.Nonempty),
          (∀ j ∈ S, T ≤ |((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) / Q ^ 2|) →
          ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k)) *
            uncappedMaximumTransform σ P.weights (hPos hu) k S hS ≤
          ENNReal.ofReal (K * Real.exp (r₁ * arcticEnvelopeHeight P u κ σ - r₀ * κ / 2 * T ^ 2)) := by
  have hr₁ : 0 < r₁ := hr₀.trans_le hr₀₁
  obtain ⟨Q₀, hQ₀, M, hM, hWalk⟩ := exists_anchoredEnvelope_exponentialMoment P.weights hJ hPos
    (show 0 < κ / 4 by positivity) hr₁
  let K := M * Real.exp (r₁ * κ / 2)
  refine ⟨Q₀, K, hQ₀, mul_pos hM (Real.exp_pos _), ?_⟩
  intro n u k T hu huk hT Q hQ h₀ h₁ σ a ha₀ ha₁ S hS hOut
  have hQp : 0 < Q := zero_lt_one.trans_le (hQ₀.trans hQ)
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_left (hr₀.le.trans h₀) hQp
  let θ := anchorRowTilt a u k
  let hθ (i : Fin (n + 1)) : θ i ∈ J := by
    dsimp only [θ, anchorRowTilt]
    split_ifs
    · exact huk
    · exact hu
  let ν := inhomogeneousProbeMeasure P.weights θ (anchorRowTilt_pos a (hPos hu) (hPos huk))
  let Z := anchoredEnvelope (finiteCenteredSteps P.weights θ (fun i (x : Fin (n + 1) → ℕ) => x i))
    (n + 1) a.val (κ / 4) Q
  obtain ⟨hInt, hBound⟩ := hWalk θ hθ (fun i (x : Fin (n + 1) → ℕ) => x i)
    (fun _ => measurable_of_countable _) (inhomogeneousProbeMeasure_independent P.weights θ _)
    (inhomogeneousProbeMeasure_evaluation P.weights θ _) a.val a.isLt.le hQ
  have hZ (x : Fin (n + 1) → ℕ) : 0 ≤ Z x := anchoredEnvelope_nonneg _ _ _ _ _ _
  have hL : (∫⁻ x, ENNReal.ofReal (Real.exp (k * Q * Z x)) ∂ν) ≤ ENNReal.ofReal M := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (r₁ * Z x)) ∂ν :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₁ (hZ x)))
      _ = ENNReal.ofReal (∫ x, Real.exp (r₁ * Z x) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hBound
  have hb := normalizedProbe_le_parabolic_majorant P (hPos hu) hk hκ.le hT a ha₀ ha₁ σ S hS hOut
  dsimp only at hb
  apply hb.trans
  apply (mul_le_mul_left' hL _).trans
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hH := arcticEnvelopeHeight_nonneg P u κ σ
  unfold K
  rw [mul_assoc M, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm _ M]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hM.le
  have hE₁ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ arcticEnvelopeHeight P u κ σ + κ / 2 by positivity)
  have hE₂ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ κ / 2 * T ^ 2 by positivity)
  nlinarith only [hE₁, hE₂]

end

end SixVertexJams.Probe
