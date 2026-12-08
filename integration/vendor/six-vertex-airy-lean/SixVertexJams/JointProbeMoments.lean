import SixVertexJams.ProbeUniformIntegrability

/-!
# Joint second moments before averaging over the probe walk

The parabolic bound controls the exponential directly on the product of
the configuration law and the inhomogeneous probe law.
-/

namespace SixVertexJams.Probe

open MeasureTheory Set Spectral
open scoped ENNReal

noncomputable section

/-- The integrand in (6.5), with the finite normalization included. -/
def normalizedProbeIntegrand (P : Parameters) {n : ℕ} (u k : ℝ)
    (a : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hS : S.Nonempty)
    (σ : Configuration (n + 1)) (x : Fin (n + 1) → ℕ) : ℝ :=
  let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
  Real.exp (probeNormalizationExponent P n u k a.val +
    k * Q * probeScaledMaximum P u Q σ a S hS x)

theorem normalizedProbeIntegrand_nonneg (P : Parameters) {n : ℕ} (u k : ℝ)
    (a : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hS : S.Nonempty)
    (σ : Configuration (n + 1)) (x : Fin (n + 1) → ℕ) :
    0 ≤ normalizedProbeIntegrand P u k a S hS σ x := Real.exp_nonneg _

theorem lintegral_normalizedProbeIntegrand (P : Parameters) {n : ℕ} {u k : ℝ}
    (hu : 0 < u) (huk : 0 < u + k) (a : Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (hS : S.Nonempty) (σ : Configuration (n + 1)) :
    (∫⁻ x, ENNReal.ofReal (normalizedProbeIntegrand P u k a S hS σ x)
      ∂(inhomogeneousProbeMeasure P.weights (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk))) =
    normalizedProbeValue P hu k σ S hS := by
  let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hm : Measurable (fun x : Fin (n + 1) → ℕ =>
      ENNReal.ofReal (Real.exp (k * Q * probeScaledMaximum P u Q σ a S hS x))) :=
    measurable_of_countable _
  unfold normalizedProbeValue
  rw [normalizedUncappedMaximumTransform P σ hu huk hQ a S hS, ← lintegral_const_mul _ hm]
  exact lintegral_congr fun x => by
    rw [normalizedProbeIntegrand, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

set_option maxHeartbeats 1200000 in
theorem integral_normalizedProbeIntegrand (P : Parameters) {n : ℕ} {u k : ℝ}
    (hu : 0 < u) (hk : 0 ≤ k) (a : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    let μ := Configuration.probabilityMeasure P.weights (n + 1)
    let huk := lt_of_lt_of_le hu (le_add_of_nonneg_right hk)
    let ν := inhomogeneousProbeMeasure P.weights (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)
    (∫ z, normalizedProbeIntegrand P u k a S hS z.1 z.2 ∂(μ.prod ν)) =
      ∫ σ, (normalizedProbeValue P hu k σ S hS).toReal ∂μ := by
  intro μ huk ν
  let F (z : Configuration (n + 1) × (Fin (n + 1) → ℕ)) := normalizedProbeIntegrand P u k a S hS z.1 z.2
  let G (σ : Configuration (n + 1)) := normalizedProbeValue P hu k σ S hS
  have hF : Measurable F := measurable_of_countable _
  have hG : Measurable G := measurable_of_countable _
  have hFG (σ : Configuration (n + 1)) : (∫⁻ x, ENNReal.ofReal (F (σ, x)) ∂ν) = G σ :=
    lintegral_normalizedProbeIntegrand P hu huk a S hS σ
  have hFinite (σ : Configuration (n + 1)) : G σ ≠ ∞ := by
    unfold G normalizedProbeValue
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (by simp) (uncappedMaximumTransform_le_one σ P.weights hu hk S hS)
  change (∫ z, F z ∂(μ.prod ν)) = ∫ σ, (G σ).toReal ∂μ
  have hNonneg : 0 ≤ᵐ[μ.prod ν] F := Filter.Eventually.of_forall fun _ => Real.exp_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hNonneg hF.aestronglyMeasurable]
  have hProd := lintegral_prod (fun z => ENNReal.ofReal (F z)) (μ := μ) (ν := ν)
    (ENNReal.measurable_ofReal.comp hF).aemeasurable
  rw [hProd]
  simp_rw [hFG]
  have hGNonneg : 0 ≤ᵐ[μ] fun σ => (G σ).toReal :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hGNonneg hG.ennreal_toReal.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_toReal (hFinite _)]

set_option maxHeartbeats 2000000 in
/-- Uniform second moments of the normalized transform before either
random input is integrated out. Exterior windows get the same Gaussian
decay as the conditional transform. -/
theorem exists_normalizedProbeIntegrand_window_secondMoment (P : Parameters) {b₀ b₁ r₀ r₁ : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) (hr₀ : 0 < r₀) (hr : r₀ ≤ r₁) :
    ∃ Q₀ K d : ℝ, 1 ≤ Q₀ ∧ 0 < K ∧ 0 < d ∧
      ∀ (n : ℕ) (u k T : ℝ) (hu : u ∈ Icc b₀ b₁) (huk : u + k ∈ Icc (b₀ / 2) (b₁ + 1)),
        0 ≤ T →
        let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
        Q₀ ≤ Q → r₀ ≤ k * Q → k * Q ≤ r₁ →
        ∀ (a : Fin (n + 1)), 0 ≤ (n + 1 : ℝ) * curveHeightAtTilt P u - a.val →
          (n + 1 : ℝ) * curveHeightAtTilt P u - a.val ≤ 1 →
          ∀ (S : Finset (Fin (n + 1))) (hS : S.Nonempty),
            (∀ j ∈ S, T ≤ |((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) / Q ^ 2|) →
            let μ := Configuration.probabilityMeasure P.weights (n + 1)
            let ν := inhomogeneousProbeMeasure P.weights (anchorRowTilt a u k)
              (anchorRowTilt_pos a (hb₀.trans_le hu.1) ((half_pos hb₀).trans_le huk.1))
            (∫⁻ z, ENNReal.ofReal (normalizedProbeIntegrand P u k a S hS z.1 z.2 ^ 2) ∂(μ.prod ν))
              ≤ ENNReal.ofReal (K * Real.exp (-d * T ^ 2)) := by
  have hr₁ := hr₀.trans_le hr
  obtain ⟨κ, _, _, hκ, _, _, _, hH⟩ := exists_arcticEnvelope_exponentialMoment P hb₀ hb
  obtain ⟨M, hM, hHeight⟩ := hH (2 * r₁) (mul_pos (by norm_num) hr₁)
  let J := Icc (b₀ / 2) (b₁ + 1)
  have hPos : J ⊆ Ioi (0 : ℝ) := fun _ h => (half_pos hb₀).trans_le h.1
  obtain ⟨Q₀, hQ₀, V, hV, hWalk⟩ := exists_anchoredEnvelope_exponentialMoment P.weights
    (Theta := J) isCompact_Icc hPos (show 0 < κ / 4 by positivity) (show 0 < 2 * r₁ by positivity)
  refine ⟨Q₀, M * V * Real.exp (r₁ * κ), r₀ * κ, hQ₀, by positivity, by positivity, ?_⟩
  intro n u k T hu huk hT Q hQ h₀ h₁ a ha₀ ha₁ S hS hOut μ ν
  let θ := anchorRowTilt a u k
  have huJ : u ∈ J := ⟨(half_le_self hb₀.le).trans hu.1, hu.2.trans (by linarith)⟩
  have hθ (i : Fin (n + 1)) : θ i ∈ J := by
    dsimp [θ, anchorRowTilt]; split_ifs
    · exact huk
    · exact huJ
  have hQp : 0 < Q := zero_lt_one.trans_le (hQ₀.trans hQ)
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_left (hr₀.le.trans h₀) hQp
  let H (σ : Configuration (n + 1)) := arcticEnvelopeHeight P u κ σ
  let Z := anchoredEnvelope (finiteCenteredSteps P.weights θ (fun i (x : Fin (n + 1) → ℕ) => x i))
    (n + 1) a.val (κ / 4) Q
  obtain ⟨hZi, hZ⟩ := hWalk θ hθ (fun i (x : Fin (n + 1) → ℕ) => x i)
    (fun _ => measurable_of_countable _) (inhomogeneousProbeMeasure_independent P.weights θ _)
    (inhomogeneousProbeMeasure_evaluation P.weights θ _) a.val a.isLt.le hQ
  obtain ⟨hHi, hHt⟩ := hHeight n u hu
  let F (σ : Configuration (n + 1)) := ENNReal.ofReal (Real.exp (2 * r₁ * H σ))
  let G (x : Fin (n + 1) → ℕ) := ENNReal.ofReal (Real.exp (2 * r₁ * Z x))
  let c := ENNReal.ofReal (Real.exp (r₁ * κ - r₀ * κ * T ^ 2))
  have hPoint (σ : Configuration (n + 1)) (x : Fin (n + 1) → ℕ) :
      ENNReal.ofReal (normalizedProbeIntegrand P u k a S hS σ x ^ 2) ≤ c * F σ * G x := by
    have hMax : probeScaledMaximum P u Q σ a S hS x ≤ H σ + Z x + κ / 2 - κ / 2 * T ^ 2 := by
      rw [probeScaledMaximum_eq_sup P u hQp]
      apply Finset.sup'_le
      intro j hj
      have h := probeScaledDifference_le_parabola P (hb₀.trans_le hu.1) hk hκ.le a ha₀ ha₁ σ x j
      let t := ((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) / Q ^ 2
      have ht : T ^ 2 ≤ t ^ 2 := by simpa only [sq_abs] using
        (sq_le_sq₀ hT (abs_nonneg t)).mpr (hOut j hj)
      change _ ≤ H σ + Z x + κ / 2 - κ / 2 * t ^ 2 at h
      exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ht (by positivity)) _)
    have hNorm := probeNormalizationExponent_nonpos P (hb₀.trans_le hu.1) hk (sub_nonneg.mp ha₀)
    have hp := mul_nonneg hk hQp.le
    have hh₀ : 0 ≤ H σ := arcticEnvelopeHeight_nonneg P u κ σ
    have hh₁ : 0 ≤ Z x := anchoredEnvelope_nonneg _ _ _ _ _ x
    dsimp only [c, F, G, normalizedProbeIntegrand]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    change 2 * (probeNormalizationExponent P n u k a.val +
      k * Q * probeScaledMaximum P u Q σ a S hS x) ≤ _
    have bMax := mul_le_mul_of_nonneg_left hMax hp
    have bUpper := mul_le_mul_of_nonneg_right h₁
      (add_nonneg (add_nonneg hh₀ hh₁) (by positivity : 0 ≤ κ / 2))
    have bLower := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ κ / 2 * T ^ 2 by positivity)
    linarith only [hNorm, bMax, bUpper, bLower]
  have hF : Measurable F := measurable_of_countable _
  have hG : Measurable G := measurable_of_countable _
  have hFC : (∫⁻ σ, F σ ∂μ) ≤ ENNReal.ofReal M := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hHi (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hHt
  have hGC : (∫⁻ x, G x ∂ν) ≤ ENNReal.ofReal V := by
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal hZi (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hZ
  let I (z : Configuration (n + 1) × (Fin (n + 1) → ℕ)) := F z.1 * G z.2
  have hI : Measurable I := (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hFG : (∫⁻ z, I z ∂(μ.prod ν)) = (∫⁻ σ, F σ ∂μ) * (∫⁻ x, G x ∂ν) :=
    lintegral_prod_mul hF.aemeasurable hG.aemeasurable
  change (∫⁻ z, ENNReal.ofReal (normalizedProbeIntegrand P u k a S hS z.1 z.2 ^ 2) ∂(μ.prod ν)) ≤ _
  calc
    _ ≤ ∫⁻ z, c * I z ∂(μ.prod ν) := lintegral_mono fun z => by
      rw [show c * I z = c * F z.1 * G z.2 from (mul_assoc c (F z.1) (G z.2)).symm]
      exact hPoint z.1 z.2
    _ = c * ((∫⁻ σ, F σ ∂μ) * (∫⁻ x, G x ∂ν)) := by rw [lintegral_const_mul _ hI, hFG]
    _ ≤ c * (ENNReal.ofReal M * ENNReal.ofReal V) := mul_le_mul_left' (mul_le_mul' hFC hGC) c
    _ = _ := by
      unfold c
      rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.exp_sub]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 1
      ring

end

end SixVertexJams.Probe
