import AHPortCompat
import AggarwalHuang.AiryRankExponential
import AggarwalHuang.RecenteringEndpointEstimates
import AggarwalHuang.RecenteringSummableAiryErrors

/-!
# The Airy endpoint estimates in Section 20.1

The fixed-time Airy rigidity bound applies uniformly to the finitely many
ranks at each endpoint. The logarithmic tolerance beats the growth in
the number of ranks.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set SixVertexJams LineEnsemble
open scoped ENNReal Topology BigOperators

noncomputable section

private theorem prop20Rank_count (n : ℕ) : prop20Bottom n + 1 = (n + 1) ^ 15 := by
  unfold prop20Bottom
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

private theorem log_rank_le_prop20 (n : ℕ) (i : Fin (prop20Bottom n + 1))
    (hLog : 1 ≤ Real.log ((n : ℝ) + 1)) :
    Real.log ((i.val : ℝ) + 2) ≤ 16 * Real.log ((n : ℝ) + 1) := by
  have hi : (i.val : ℝ) + 2 ≤ ((n : ℝ) + 1) ^ 15 + 1 := by
    have h : i.val + 1 ≤ (n + 1) ^ 15 := by rw [← prop20Rank_count]; exact Nat.succ_le_of_lt i.isLt
    exact_mod_cast Nat.add_le_add_right h 1
  have hpow : 1 ≤ ((n : ℝ) + 1) ^ 15 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hLe : (i.val : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) ^ 15 := by linarith
  have h := Real.log_le_log (show 0 < (i.val : ℝ) + 2 by positivity) hLe
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_pow] at h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h h2
  linarith only [h, h2, hLog]

private theorem scaledReferenceProfile_compl_subset (n : ℕ) (t u : ℝ)
    (hu : u = (Real.log ((n : ℝ) + 1)) ^ 2) :
    scaledParabolicAiry ⁻¹'
      (referenceProfileEvent (prop20Bottom n) t (prop20AiryEndpointTolerance n))ᶜ ⊆
      ⋃ i : Fin (prop20Bottom n + 1), {L : Ensemble |
        u * ((i.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ |L i t + airyClassicalDepth i|} := by
  intro L h
  change ¬ ∀ i : Fin (prop20Bottom n + 1),
    |scaledParabolicAiry L i t - airyReferenceHeight i t| ≤ prop20AiryEndpointTolerance n i at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [scaledParabolicAiry_reference_error L i t] at hi
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change u * ((i.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ |L i t + airyClassicalDepth i|
  rw [hu]
  exact (le_of_lt (lt_of_not_ge hi)).trans (div_le_self (abs_nonneg _) h2)

set_option maxHeartbeats 1000000 in
/-- The actual stationary Airy law satisfies the fixed-time endpoint input of Section 20.1. -/
theorem hasProp20AiryEndpointControl_of_stationaryLaw {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble)) :
    HasProp20AiryEndpointControl ((A : Measure Ensemble).map scaledParabolicAiry) := by
  let S := (A : Measure Ensemble).map scaledParabolicAiry
  letI : IsProbabilityMeasure S :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  obtain ⟨B, C, c, hB, hC, hc, hTail⟩ := airyRankDeviation_exponential_rankScale
  intro sign
  let t (n : ℕ) := if sign then prop20Radius n else -prop20Radius n
  let E (n : ℕ) := referenceProfileEvent (prop20Bottom n) (t n) (prop20AiryEndpointTolerance n)
  let l (n : ℕ) := Real.log ((n : ℝ) + 1)
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_referenceProfileEvent _ _ _
  have hL : Tendsto l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  have hSmall : Tendsto (fun n => ENNReal.ofReal (C * Real.exp (-(l n)))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)).const_mul C)
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  have hCompl : Tendsto (fun n => S (E n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSmall
    · exact Eventually.of_forall fun _ => zero_le
    · filter_upwards [hL.eventually_ge_atTop (max 1 (max (16 * B) (16 / c)))] with n hn
      have hl : 1 ≤ l n := (le_max_left _ _).trans hn
      have hBl : 16 * B ≤ l n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hcl : 16 / c ≤ l n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      have hcl' : 16 ≤ c * l n := by
        have h := (div_le_iff₀ hc).1 hcl
        simpa only [mul_comm] using h
      let P : Fin (prop20Bottom n + 1) → Set Ensemble := fun i =>
        {L | (l n) ^ 2 * ((i.val : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ |L i (t n) + airyClassicalDepth i|}
      have hpre : (A : Measure Ensemble) (scaledParabolicAiry ⁻¹' (E n)ᶜ) ≤
          (A : Measure Ensemble) (⋃ i, P i) :=
        measure_mono (scaledReferenceProfile_compl_subset n (t n) ((l n) ^ 2) rfl)
      have hPi (i : Fin (prop20Bottom n + 1)) :
          (A : Measure Ensemble) (P i) ≤ ENNReal.ofReal (C * Real.exp (-c * (l n) ^ 2)) := by
        apply hTail hA (t n) i ((l n) ^ 2)
        calc
          B * Real.log ((i.val : ℝ) + 2) ≤ B * (16 * l n) :=
            mul_le_mul_of_nonneg_left (log_rank_le_prop20 n i hl) hB.le
          _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hBl (zero_le_one.trans hl)]
      have hCard : ((prop20Bottom n : ℝ) + 1) = Real.exp (15 * l n) := by
        have hR : ((prop20Bottom n : ℝ) + 1) = ((n : ℝ) + 1) ^ 15 := by
          exact_mod_cast prop20Rank_count n
        rw [hR]
        have hExp := Real.exp_nat_mul 15 (l n)
        norm_num at hExp
        rw [hExp, show l n = Real.log ((n : ℝ) + 1) from rfl, Real.exp_log (by positivity)]
      calc
        S (E n)ᶜ = (A : Measure Ensemble) (scaledParabolicAiry ⁻¹' (E n)ᶜ) :=
          Measure.map_apply measurable_scaledParabolicAiry (hE n).compl
        _ ≤ (A : Measure Ensemble) (⋃ i, P i) := hpre
        _ ≤ ∑' i, (A : Measure Ensemble) (P i) := measure_iUnion_le P
        _ ≤ ∑' _i : Fin (prop20Bottom n + 1),
            ENNReal.ofReal (C * Real.exp (-c * (l n) ^ 2)) := ENNReal.tsum_le_tsum hPi
        _ = ENNReal.ofReal (((prop20Bottom n : ℝ) + 1) * (C * Real.exp (-c * (l n) ^ 2))) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [hCard, mul_left_comm, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
          nlinarith only [mul_le_mul_of_nonneg_right hcl' (zero_le_one.trans hl)]
  change Tendsto (fun n => S (E n)) atTop (𝓝 1)
  simp_rw [measure_compl (hE _) (measure_ne_top S _), measure_univ] at hCompl
  exact (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun _ => prob_le_one)).mp hCompl

end

end AggarwalHuang
