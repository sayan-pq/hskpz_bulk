import SixVertexJams.ParabolicEnvelope
import SixVertexJams.ConfigurationMeasure
import SixVertexJams.ProbeEnvelope

/-!
# Uniform exponential moments of the top-path envelope
-/

namespace SixVertexJams.Probe

open MeasureTheory Set Spectral

noncomputable section

theorem configurationMeasure_envelope_tail_eq (P : Parameters) {n : ℕ} (u κ h : ℝ) :
    (Configuration.probabilityMeasure P.weights (n + 1)).real
      {σ : Configuration (n + 1) | h < arcticEnvelopeHeight P u κ σ} =
      configurationEventMass P.weights {σ : Configuration (n + 1) | h < arcticEnvelopeHeight P u κ σ} := by
  classical
  rw [configurationEventMass, Configuration.probabilityMeasure_real_eq_sum]

/-- The configuration envelope of Lemma 5.2 has a uniformly bounded
exponential moment at every positive argument. -/
theorem exists_arcticEnvelope_exponentialMoment (P : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ κ C c : ℝ, 0 < κ ∧ 0 < C ∧ 0 < c ∧
      (∀ n u h, u ∈ Icc a b → 0 ≤ h →
        (Configuration.probabilityMeasure P.weights (n + 1)).real
          {σ | h < arcticEnvelopeHeight P u κ σ} ≤ C * Real.exp (-c * h ^ (3 / 2 : ℝ))) ∧
      ∀ t : ℝ, 0 < t → ∃ K > 0, ∀ n u, u ∈ Icc a b →
        let μ := Configuration.probabilityMeasure P.weights (n + 1)
        Integrable (fun σ => Real.exp (t * arcticEnvelopeHeight P u κ σ)) μ ∧
        (∫ σ, Real.exp (t * arcticEnvelopeHeight P u κ σ) ∂μ) ≤ K := by
  obtain ⟨κ, C, c, hκ, hC, hc, h⟩ := arcticEnvelopeHeight_tail P ha hab
  have hTail (n : ℕ) (u h₀ : ℝ) (hu : u ∈ Icc a b) (hh : 0 ≤ h₀) :
      (Configuration.probabilityMeasure P.weights (n + 1)).real {σ | h₀ < arcticEnvelopeHeight P u κ σ} ≤
        C * Real.exp (-c * h₀ ^ (3 / 2 : ℝ)) := by
    rw [configurationMeasure_envelope_tail_eq P u κ h₀]
    exact h n u h₀ hu hh
  refine ⟨κ, C, c, hκ, hC, hc, hTail, ?_⟩
  intro t ht
  let L := ((t + 1) / c) ^ 2
  let D := max C (Real.exp ((t + 1) * L))
  let K := max 1 D * Real.exp (2 * t + 1) / (1 - Real.exp (-1))
  have hDen : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hK : 0 < K := by
    unfold K
    exact div_pos (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (Real.exp_pos _)) hDen
  refine ⟨K, hK, ?_⟩
  intro n u hu μ
  have hDom (h₀ : ℝ) (hh : 0 ≤ h₀) : μ.real {σ | h₀ < arcticEnvelopeHeight P u κ σ} ≤
      D * Real.exp (-(t + 1) * h₀) := by
    by_cases hSmall : h₀ < L
    · apply measureReal_le_one.trans
      calc
        1 ≤ Real.exp ((t + 1) * L + (-(t + 1) * h₀)) :=
          Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left hSmall.le (show 0 ≤ t + 1 by positivity)])
        _ = _ := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    · have hSqrt : (t + 1) / c ≤ Real.sqrt h₀ :=
        (Real.le_sqrt (by positivity) hh).mpr (le_of_not_gt hSmall)
      have hPow : h₀ ^ (3 / 2 : ℝ) = h₀ * Real.sqrt h₀ := by
        have e := pow_sqrt hh 3
        norm_num only [Nat.cast_ofNat] at e
        rw [← e, pow_succ, Real.sq_sqrt hh]
      have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hSqrt) hh
      refine (hTail n u h₀ hu hh).trans ?_
      apply mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr _) (Real.exp_nonneg _)
        (hC.le.trans (le_max_left _ _))
      rw [hPow]
      nlinarith only [hmul]
  exact exponentialMoment_of_exponentialTail (μ := μ) (measurable_of_countable _)
    (arcticEnvelopeHeight_nonneg P u κ) ht hDom

end

end SixVertexJams.Probe
