import AggarwalHuang.AiryAsymptotics
import AggarwalHuang.AiryVariance

/-!
# Fixed-time Airy order statistics

The rank inequalities are count deviations. The sharp mean and logarithmic
variance give quantitative fixed-time bounds by Chebyshev's inequality.
-/

namespace AggarwalHuang

open MeasureTheory Set Filter SixVertexJams Airy LineEnsemble ProbabilityTheory
open scoped ENNReal

noncomputable section

theorem measure_rank_above_le_countDeviation {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) (j : ℕ) (r : ℝ)
    (h : (∫ L, (airyCountAbove t s L).toReal ∂μ) + r ≤ (j : ℝ) + 1) :
    μ {L | s < L j t} ≤ μ {L | r ≤ |(airyCountAbove t s L).toReal -
      (∫ L', (airyCountAbove t s L').toReal ∂μ)|} := by
  apply measure_mono_ae
  filter_upwards [hμ.2.1, airyCountAbove_natCast_ae hμ t s] with L hOrder hCount
  intro hRank
  obtain ⟨k, hk⟩ := hCount
  have h₁ := (rank_above_iff_count_above hOrder t s j).mp hRank
  rw [hk] at h₁
  have hjk : j < k := by exact_mod_cast h₁
  have hReal : (j : ℝ) + 1 ≤ (airyCountAbove t s L).toReal := by
    rw [hk, ENNReal.toReal_natCast]
    exact_mod_cast Nat.succ_le_of_lt hjk
  apply (show r ≤ (airyCountAbove t s L).toReal -
    (∫ L', (airyCountAbove t s L').toReal ∂μ) by linarith).trans
  exact le_abs_self _

theorem measure_rank_le_le_countDeviation {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) (j : ℕ) (r : ℝ)
    (h : (j : ℝ) + r ≤ ∫ L, (airyCountAbove t s L).toReal ∂μ) :
    μ {L | L j t ≤ s} ≤ μ {L | r ≤ |(airyCountAbove t s L).toReal -
      (∫ L', (airyCountAbove t s L').toReal ∂μ)|} := by
  apply measure_mono_ae
  filter_upwards [hμ.2.1, airyCountAbove_natCast_ae hμ t s] with L hOrder hCount
  intro hRank
  obtain ⟨k, hk⟩ := hCount
  have h₁ := (rank_le_iff_count_le hOrder t s j).mp hRank
  rw [hk] at h₁
  have hReal : (airyCountAbove t s L).toReal ≤ (j : ℝ) := by
    rw [hk, ENNReal.toReal_natCast]
    exact_mod_cast h₁
  apply (show r ≤ -((airyCountAbove t s L).toReal -
    (∫ L', (airyCountAbove t s L').toReal ∂μ)) by linarith).trans
  exact neg_le_abs _

/-- The positive depth corresponding to the classical location of zero-based rank (j). -/
def airyClassicalDepth (j : ℕ) : ℝ :=
  (3 * Real.pi / 2 * ((j : ℝ) + 1)) ^ (2 / 3 : ℝ)

def airyMeanCoefficient : ℝ := 2 / (3 * Real.pi)

theorem airyMeanCoefficient_pos : 0 < airyMeanCoefficient := by
  unfold airyMeanCoefficient
  positivity

theorem airyClassicalDepth_pos (j : ℕ) : 0 < airyClassicalDepth j := by
  unfold airyClassicalDepth
  positivity

theorem rpow_three_halves (x : ℝ) (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem airyClassicalDepth_mean (j : ℕ) :
    airyMeanCoefficient * (airyClassicalDepth j * Real.sqrt (airyClassicalDepth j)) = (j : ℝ) + 1 := by
  rw [← rpow_three_halves _ (airyClassicalDepth_pos j)]
  unfold airyClassicalDepth airyMeanCoefficient
  rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have := Real.pi_pos
  field_simp

private theorem measure_airyCountAbove_deviation_variance {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t X r C : ℝ) (hr : 0 < r)
    (hC : variance (fun L => (airyCountAbove t (-X) L).toReal) μ ≤ C * (1 + Real.log X)) :
    μ {L | r ≤ |(airyCountAbove t (-X) L).toReal -
      (∫ L', (airyCountAbove t (-X) L').toReal ∂μ)|} ≤
        ENNReal.ofReal (C * (1 + Real.log X) / r ^ 2) := by
  letI : IsProbabilityMeasure μ := hμ.1
  refine (meas_ge_le_variance_div_sq (memLp_airyCountAbove hμ t (-X)) hr).trans ?_
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC (sq_nonneg _))

/-- A fixed-time rank tail from the logarithmic count variance. The parameter (u) is
in units of the inverse square root of the classical depth. -/
theorem airyRankDeviation_chebyshev :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ {μ : Measure Ensemble}, IsStationaryAiryLaw μ →
      ∀ (t : ℝ) (j : ℕ) (u : ℝ), B ≤ u →
        4 ≤ airyClassicalDepth j → u / Real.sqrt (airyClassicalDepth j) ≤ airyClassicalDepth j / 2 →
        μ {L | u / Real.sqrt (airyClassicalDepth j) < |L j t + airyClassicalDepth j|} ≤
          ENNReal.ofReal (C * (2 + Real.log (airyClassicalDepth j)) / u ^ 2) := by
  obtain ⟨A, hA, hMean⟩ := airyCountAbove_mean_estimate
  obtain ⟨V, hV, hVar⟩ := airyCountAbove_variance_log_bound
  let α := airyMeanCoefficient
  have hα : 0 < α := airyMeanCoefficient_pos
  let B := 2 * (A + 1) / α
  let C := 8 * V / α ^ 2
  have hBp : 0 < B := by unfold B; positivity
  refine ⟨B, C, hBp, by unfold C; positivity, fun {μ} hμ t j u hBu hQ hδ => ?_⟩
  let q := airyClassicalDepth j
  let δ := u / Real.sqrt q
  let d := α * u / 2
  have hu : 0 < u := hBp.trans_le hBu
  have hq : 0 < q := airyClassicalDepth_pos j
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hδp : 0 < δ := div_pos hu hsq
  have hd : 0 < d := by unfold d; positivity
  have hAdu : A + 1 ≤ d := by
    have h := (div_le_iff₀ hα).mp hBu
    unfold d
    linarith
  have hx₁ : 2 ≤ q - δ := by linarith
  have hx₂ : 2 ≤ q + δ := by linarith
  have hx₁p : 0 < q - δ := by linarith
  have hx₂p : 0 < q + δ := by linarith
  have hEq : α * (q * Real.sqrt q) = (j : ℝ) + 1 := airyClassicalDepth_mean j
  have hU : δ * Real.sqrt q = u := div_mul_cancel₀ _ hsq.ne'
  have hLess : α * ((q - δ) * Real.sqrt (q - δ)) ≤ ((j : ℝ) + 1) - α * u := by
    have hS : Real.sqrt (q - δ) ≤ Real.sqrt q := Real.sqrt_le_sqrt (by linarith)
    calc
      _ ≤ α * ((q - δ) * Real.sqrt q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hx₁p.le) hα.le
      _ = _ := by rw [← hEq, ← hU]; ring
  have hMore : ((j : ℝ) + 1) + α * u ≤ α * ((q + δ) * Real.sqrt (q + δ)) := by
    have hS : Real.sqrt q ≤ Real.sqrt (q + δ) := Real.sqrt_le_sqrt (by linarith)
    calc
      _ = α * ((q + δ) * Real.sqrt q) := by rw [← hEq, ← hU]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hx₂p.le) hα.le
  have hMeanUpper := hMean hμ t (q - δ) (by linarith)
  have hMeanLower := hMean hμ t (q + δ) (by linarith)
  rw [rpow_three_halves _ hx₁p] at hMeanUpper
  rw [rpow_three_halves _ hx₂p] at hMeanLower
  change |(∫ L, (airyCountAbove t (-(q - δ)) L).toReal ∂μ) -
    α * ((q - δ) * Real.sqrt (q - δ))| ≤ A at hMeanUpper
  change |(∫ L, (airyCountAbove t (-(q + δ)) L).toReal ∂μ) -
    α * ((q + δ) * Real.sqrt (q + δ))| ≤ A at hMeanLower
  have hM₁ : (∫ L, (airyCountAbove t (-(q - δ)) L).toReal ∂μ) + d ≤ (j : ℝ) + 1 := by
    linarith only [(abs_le.mp hMeanUpper).2, hLess, hAdu, show α * u = 2 * d by unfold d; ring]
  have hM₂ : (j : ℝ) + d ≤ ∫ L, (airyCountAbove t (-(q + δ)) L).toReal ∂μ := by
    linarith only [(abs_le.mp hMeanLower).1, hMore, hAdu, show α * u = 2 * d by unfold d; ring]
  have hLog {X : ℝ} (hXp : 0 < X) (hXq : X ≤ 2 * q) : 1 + Real.log X ≤ 2 + Real.log q := by
    have h := Real.log_le_log hXp hXq
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hq.ne'] at h
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h2
    linarith
  have hUpper :
      μ {L | -(q - δ) < L j t} ≤ ENNReal.ofReal (V * (2 + Real.log q) / d ^ 2) := by
    refine (measure_rank_above_le_countDeviation hμ t _ j d hM₁).trans
      ((measure_airyCountAbove_deviation_variance hμ t _ d V hd (hVar hμ t _ hx₁)).trans ?_)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hLog hx₁p (by linarith)) hV) (sq_nonneg _))
  have hLower :
      μ {L | L j t ≤ -(q + δ)} ≤ ENNReal.ofReal (V * (2 + Real.log q) / d ^ 2) := by
    refine (measure_rank_le_le_countDeviation hμ t _ j d hM₂).trans
      ((measure_airyCountAbove_deviation_variance hμ t _ d V hd (hVar hμ t _ hx₂)).trans ?_)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hLog hx₂p (by linarith)) hV) (sq_nonneg _))
  have hSub : {L : Ensemble | δ < |L j t + q|} ⊆
      {L : Ensemble | -(q - δ) < L j t} ∪ {L : Ensemble | L j t ≤ -(q + δ)} := by
    intro L hL
    change δ < |L j t + q| at hL
    rcases lt_abs.mp hL with h | h
    · exact Or.inl (by change -(q - δ) < L j t; linarith)
    · exact Or.inr (by change L j t ≤ -(q + δ); linarith)
  have hprob := ((measure_mono hSub).trans (measure_union_le _ _)).trans (add_le_add hUpper hLower)
  have hNonneg : 0 ≤ V * (2 + Real.log q) / d ^ 2 := by
    have h := Real.log_nonneg (show 1 ≤ q by linarith)
    positivity
  change μ {L | δ < |L j t + q|} ≤ _
  refine hprob.trans_eq ?_
  rw [← ENNReal.ofReal_add hNonneg hNonneg]
  congr 1
  unfold C d
  field_simp
  ring

end

end AggarwalHuang
