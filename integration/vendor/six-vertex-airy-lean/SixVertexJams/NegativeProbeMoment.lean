import SixVertexJams.NormalizedProbe
import SixVertexJams.ConfigurationMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The negative-probe moment and its lower-tail estimate
-/

namespace SixVertexJams.Probe

open MeasureTheory Set Spectral
open scoped BigOperators ENNReal

noncomputable section

def anchoredProbeJointLaw (P : Parameters) {n : ℕ} {u k : ℝ} (hu : 0 < u) (huk : 0 < u + k)
    (a : Fin (n + 1)) : Measure (Configuration (n + 1) × (Fin (n + 1) → ℕ)) :=
  (Configuration.probabilityMeasure P.weights (n + 1)).prod
    (inhomogeneousProbeMeasure P.weights (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk))

instance anchoredProbeJointLaw_isProbability (P : Parameters) {n : ℕ} {u k : ℝ}
    (hu : 0 < u) (huk : 0 < u + k) (a : Fin (n + 1)) :
    IsProbabilityMeasure (anchoredProbeJointLaw P hu huk a) := by
  unfold anchoredProbeJointLaw
  infer_instance

def fullProbeScaledPeak (P : Parameters) {n : ℕ} (u Q : ℝ) (a : Fin (n + 1))
    (z : Configuration (n + 1) × (Fin (n + 1) → ℕ)) : ℝ :=
  probeScaledMaximum P u Q z.1 a Finset.univ Finset.univ_nonempty z.2

theorem anchoredProbeJointMoment_le_rejection (P : Parameters) {n : ℕ}
    {u k Q : ℝ} (hu : 0 < u) (huk : 0 < u + k) (hk : k ≤ 0) (hQ : 0 < Q) (a : Fin (n + 1)) :
    ENNReal.ofReal (Real.exp (probeNormalizationExponent P n u k a.val)) *
        (∫⁻ z, ENNReal.ofReal (Real.exp (k * Q * fullProbeScaledPeak P u Q a z))
          ∂(anchoredProbeJointLaw P hu huk a)) ≤
      ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k) *
        meanRejectionTransform P.weights n u k) := by
  let r := Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k)
  let c := ENNReal.ofReal (Real.exp (probeNormalizationExponent P n u k a.val))
  let f (z : Configuration (n + 1) × (Fin (n + 1) → ℕ)) :=
    ENNReal.ofReal (Real.exp (k * Q * fullProbeScaledPeak P u Q a z))
  have hf : Measurable f := measurable_of_countable _
  change c * (∫⁻ z, f z ∂(anchoredProbeJointLaw P hu huk a)) ≤
    ENNReal.ofReal (r * meanRejectionTransform P.weights n u k)
  rw [anchoredProbeJointLaw, lintegral_prod _ hf.aemeasurable, lintegral_countable', tsum_fintype,
    Finset.mul_sum, meanRejectionTransform, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_le_sum
    intro σ _
    rw [← mul_assoc, Configuration.probabilityMeasure_singleton]
    have he := normalizedUncappedMaximumTransform P σ hu huk hQ a Finset.univ Finset.univ_nonempty
    change ENNReal.ofReal r * uncappedMaximumTransform σ P.weights hu k Finset.univ Finset.univ_nonempty =
      c * (∫⁻ x, f (σ, x) ∂inhomogeneousProbeMeasure P.weights (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)) at he
    rw [← he, fullUncappedMaximumTransform_eq σ P.weights hu k]
    have hComp := (expRejection_bounds_neg σ P.weights P.weights_admissible hu hk).1
    have hp := (σ.probability_pos P.weights).le
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul hp, ← mul_assoc,
      mul_right_comm (ENNReal.ofReal r)]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal hComp) _
  · intro σ _
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (σ.probability_pos P.weights).le
      (expRejectionTransform_nonneg σ P.weights P.weights_admissible hu k))

theorem exists_anchoredProbeJointMoment_bound (P : Parameters) {a b : ℝ} (ha : 0 < a) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ n u k Q, u ∈ Icc a b → -δ ≤ k → k < 0 → 0 < Q →
      ∀ (h₀ : 0 < u) (h₁ : 0 < u + k) (anchor : Fin (n + 1)),
        0 ≤ (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val →
        (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val ≤ 1 →
        (∫⁻ z, ENNReal.ofReal (Real.exp (k * Q * fullProbeScaledPeak P u Q anchor z))
          ∂(anchoredProbeJointLaw P h₀ h₁ anchor)) ≤ ENNReal.ofReal K := by
  have hSub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ ht => ha.trans_le ht.1
  obtain ⟨δ₀, C, hδ₀, hC, _, hBound⟩ := arctic_meanRejection_small_probe P _ isCompact_Icc hSub
  obtain ⟨D, hD, hMGF⟩ := exists_stepCenteredLogMGF_bound P.weights ha (b := b)
  let δ := min (δ₀ / 2) (a / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos ha)
  let K := Real.exp (D * δ ^ 2) * (1 + C * δ)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro n u k Q hu hkδ hk hQ h₀ h₁ anchor hA hA'
  have hkAbs : |k| ≤ δ := by rw [abs_of_neg hk]; linarith
  have hkSmall : |k| < δ₀ := hkAbs.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
  have hMGFsmall : |-k| ≤ a / 2 := by rw [abs_neg]; exact hkAbs.trans (min_le_right _ _)
  have hRow := (le_abs_self _).trans (hMGF u hu (-k) hMGFsmall)
  rw [stepCenteredLogMGF, sub_neg_eq_add, ← stepLogTransform, neg_mul, sub_neg_eq_add, neg_sq] at hRow
  let t := (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val
  have ht : 0 ≤ t := hA
  have ht' : t ≤ 1 := hA'
  have hPhase := (arcticPhaseIncrement_integral_and_sign P h₀ h₁).2.2 hk
  let E := probeNormalizationExponent P n u k anchor.val
  have hE : -E ≤ D * δ ^ 2 := by
    have hNonpos : (n + 1 : ℝ) * arcticPhaseIncrement P u k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hPhase.le
    have hKD : k ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hδ.le])
    have hR : t * (stepLogTransform P.weights u k + k * stepMean P.weights u) ≤ D * δ ^ 2 := by
      calc
        _ ≤ t * (D * k ^ 2) := mul_le_mul_of_nonneg_left hRow ht
        _ ≤ D * k ^ 2 := mul_le_of_le_one_left (by positivity) ht'
        _ ≤ _ := mul_le_mul_of_nonneg_left hKD hD.le
    change -(-(n + 1 : ℝ) * arcticPhaseIncrement P u k -
      t * (stepLogTransform P.weights u k + k * stepMean P.weights u)) ≤ _
    linarith only [hNonpos, hR]
  have hm := (abs_le.mp (hBound n u k hu hkSmall)).2
  have hm' : Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k) *
      meanRejectionTransform P.weights n u k ≤ 1 + C * δ := by
    linarith only [hm, mul_le_mul_of_nonneg_left hkAbs hC.le]
  have h := (anchoredProbeJointMoment_le_rejection P h₀ h₁ hk.le hQ anchor).trans
    (ENNReal.ofReal_le_ofReal hm')
  have hi := mul_le_mul_left' h (ENNReal.ofReal (Real.exp (-E)))
  change ENNReal.ofReal (Real.exp (-E)) * (ENNReal.ofReal (Real.exp E) * _) ≤ _ at hi
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hi
  exact hi.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hE) (by positivity)))

/-- Markov's inequality for the peak under any probability measure. -/
theorem measureReal_probePeak_lt_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Ω → ℝ) (hS : Measurable S)
    {k Q d K : ℝ} (hk : k ≤ 0) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (h : (∫⁻ z, ENNReal.ofReal (Real.exp (k * Q * S z)) ∂μ) ≤ ENNReal.ofReal K) :
    μ.real {z | S z < -d} ≤ K * Real.exp (k * Q * d) := by
  let f (z : Ω) := ENNReal.ofReal (Real.exp (k * Q * S z))
  let ε := Real.exp (-(k * Q * d))
  have hε : 0 < ε := Real.exp_pos _
  have hF : Measurable f := ENNReal.measurable_ofReal.comp ((measurable_const.mul hS).exp)
  have hA : {z | S z < -d} ⊆ {z | ENNReal.ofReal ε ≤ f z} := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    have hz' : S z ≤ -d := hz.le
    have hw := mul_le_mul_of_nonpos_left hz' (mul_nonpos_of_nonpos_of_nonneg hk hQ)
    linarith only [hw]
  have hB := (mul_le_mul_left' (measure_mono (μ := μ) hA) (ENNReal.ofReal ε)).trans
    ((mul_meas_ge_le_lintegral hF _).trans h)
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal hK] at hR
  have h' : K / ε = K * Real.exp (k * Q * d) := by dsimp [ε]; rw [Real.exp_neg, div_inv_eq_mul]
  rw [← h']
  exact (le_div_iff₀ hε).mpr (by simpa only [Measure.real, mul_comm] using hR)

end

end SixVertexJams.Probe
