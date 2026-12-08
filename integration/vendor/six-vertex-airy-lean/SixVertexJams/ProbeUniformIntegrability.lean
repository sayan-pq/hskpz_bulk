import SixVertexJams.ProbeScalingLimit
import SixVertexJams.UncappedProbeComparison

/-!
# Uniform integrability and exterior bounds for the limiting probe
-/

namespace SixVertexJams.Probe

open Set MeasureTheory Spectral
open scoped ENNReal

noncomputable section

def normalizedProbeValue (P : Parameters) {n : ℕ} {u : ℝ}
    (hu : 0 < u) (k : ℝ) (σ : Configuration (n + 1))
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k)) *
    uncappedMaximumTransform σ P.weights hu k S hS

def normalizedRejectionValue (P : Parameters) {n : ℕ} (u k : ℝ) (σ : Configuration (n + 1)) : ℝ :=
  Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k) * expRejectionTransform σ P.weights u k

theorem normalizedProbeValue_toReal (P : Parameters) {n : ℕ} {u : ℝ} (hu : 0 < u)
    (k : ℝ) (σ : Configuration (n + 1)) (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    (normalizedProbeValue P hu k σ S hS).toReal =
      Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k) * (uncappedMaximumTransform σ P.weights hu k S hS).toReal := by
  rw [normalizedProbeValue, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem normalizedRejectionValue_error_le (P : Parameters) {n : ℕ} {u k : ℝ}
    (hu : 0 < u) (hk : 0 ≤ k) (σ : Configuration (n + 1))
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) (hT : Sᶜ.Nonempty) :
    |normalizedRejectionValue P u k σ - (normalizedProbeValue P hu k σ S hS).toReal| ≤
      (1 - Real.exp (-k)) * (normalizedProbeValue P hu k σ Finset.univ Finset.univ_nonempty).toReal +
        (normalizedProbeValue P hu k σ Sᶜ hT).toReal := by
  let Q := (uncappedMaximumTransform σ P.weights hu k Finset.univ Finset.univ_nonempty).toReal
  let Q₁ := (uncappedMaximumTransform σ P.weights hu k S hS).toReal
  let Q₂ := (uncappedMaximumTransform σ P.weights hu k Sᶜ hT).toReal
  let c := Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k)
  have hFin (U : Finset (Fin (n + 1))) (hU : U.Nonempty) : uncappedMaximumTransform σ P.weights hu k U hU ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (uncappedMaximumTransform_le_one σ P.weights hu hk U hU)
  have hSplit : Q ≤ Q₁ + Q₂ := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin S hS, hFin Sᶜ hT⟩)
      (uncappedMaximumTransform_le_split σ P.weights hu k S hS hT)
    rwa [ENNReal.toReal_add (hFin S hS) (hFin Sᶜ hT)] at h
  have hErr := abs_rejection_sub_uncappedMaximum σ P.weights P.weights_admissible hu hk S hS
  have hErr' : |expRejectionTransform σ P.weights u k - Q₁| ≤ (1 - Real.exp (-k)) * Q + Q₂ := by
    apply hErr.trans
    change (1 - Real.exp (-k)) * Q + Q - Q₁ ≤ _
    linarith only [hSplit]
  rw [normalizedRejectionValue, normalizedProbeValue_toReal, normalizedProbeValue_toReal,
    normalizedProbeValue_toReal]
  change |c * expRejectionTransform σ P.weights u k - c * Q₁| ≤
    (1 - Real.exp (-k)) * (c * Q) + c * Q₂
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hErr' (Real.exp_nonneg _)).trans_eq (by ring)

/-- The second-moment bound in the localization step of Lemma 6.8.
Choosing `T = 0` and all cuts gives uniform integrability. Choosing the
complement of a finite window gives the Gaussian exterior bound. -/
theorem exists_normalizedProbe_window_secondMoment (P : Parameters) {a b r₀ r₁ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hr₀ : 0 < r₀) (hrr : r₀ ≤ r₁) :
    ∃ Q₀ K d : ℝ, 1 ≤ Q₀ ∧ 0 < K ∧ 0 < d ∧
      ∀ (n : ℕ) (u k T : ℝ) (hu : u ∈ Icc a b), u + k ∈ Icc (a / 2) (b + 1) → 0 ≤ T →
        let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
        Q₀ ≤ Q → r₀ ≤ k * Q → k * Q ≤ r₁ →
        ∀ (anchor : Fin (n + 1)), 0 ≤ (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val →
          (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val ≤ 1 →
          ∀ (S : Finset (Fin (n + 1))) (hS : S.Nonempty),
            (∀ j ∈ S, T ≤ |((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) / Q ^ 2|) →
            (∫⁻ σ, (normalizedProbeValue P (ha.trans_le hu.1) k σ S hS) ^ 2
                ∂Configuration.probabilityMeasure P.weights (n + 1)) ≤
              ENNReal.ofReal (K * Real.exp (-d * T ^ 2)) := by
  obtain ⟨κ, _, _, hκ, _, _, _, hH⟩ := exists_arcticEnvelope_exponentialMoment P ha hab
  let J := Icc (a / 2) (b + 1)
  have hJ : IsCompact J := isCompact_Icc
  have hPos : J ⊆ Ioi (0 : ℝ) := fun _ h => (half_pos ha).trans_le h.1
  obtain ⟨Q₀, K₀, hQ₀, hK₀, hBound⟩ := exists_normalizedProbe_window_bound P J hJ hPos hκ hr₀ hrr
  obtain ⟨B, hB, hExpH⟩ := hH (2 * r₁) (mul_pos (by norm_num) (hr₀.trans_le hrr))
  refine ⟨Q₀, K₀ ^ 2 * B, r₀ * κ, hQ₀, by positivity, by positivity, ?_⟩
  intro n u k T hu huk hT Q hQ h₀ h₁ anchor ha₀ ha₁ S hS hOut
  have huJ : u ∈ J := ⟨(half_le_self ha.le).trans hu.1, hu.2.trans (by linarith)⟩
  let μ := Configuration.probabilityMeasure P.weights (n + 1)
  let G (σ : Configuration (n + 1)) := ENNReal.ofReal (Real.exp (2 * r₁ * arcticEnvelopeHeight P u κ σ))
  let A := K₀ ^ 2 * Real.exp (-r₀ * κ * T ^ 2)
  have hG : Measurable G := measurable_of_countable _
  have hUpper : (∫⁻ σ, G σ ∂μ) ≤ ENNReal.ofReal B := by
    obtain ⟨hInt, hBnd⟩ := hExpH n u hu
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hBnd
  have hpoint (σ : Configuration (n + 1)) :
      (normalizedProbeValue P (ha.trans_le hu.1) k σ S hS) ^ 2 ≤ ENNReal.ofReal A * G σ := by
    have h := hBound n u k T huJ huk hT hQ h₀ h₁ σ anchor ha₀ ha₁ S hS hOut
    have hSq := pow_le_pow_left' h 2
    apply hSq.trans_eq
    rw [← ENNReal.ofReal_pow (by positivity)]
    unfold A G
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  change (∫⁻ σ, (normalizedProbeValue P (ha.trans_le hu.1) k σ S hS) ^ 2 ∂μ) ≤ _
  apply (lintegral_mono hpoint).trans
  rw [lintegral_const_mul _ hG]
  apply (mul_le_mul_left' hUpper (ENNReal.ofReal A)).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  unfold A
  congr 1
  ring

end

end SixVertexJams.Probe
