import AggarwalHuang.AiryRankTails
import AggarwalHuang.AiryConcentration

/-!
# Exponential fixed-time Airy rank rigidity

The centered count bound controls deviations near and below the classical
location. Above positive thresholds the matching factorial moment controls
every rank and also gives the bound for arbitrarily large deviations.
-/

namespace AggarwalHuang

open MeasureTheory Set Filter SixVertexJams Airy AiryCells LineEnsemble ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

/-- The probability of a positive-location upper tail decays exponentially in
the product of the spatial threshold and the one-based rank. -/
theorem airyRank_above_exp_positive :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {μ : Measure Ensemble}, IsStationaryAiryLaw μ →
      ∀ (t s : ℝ) (j : ℕ), μ {L | s < L j t} ≤
        ENNReal.ofReal (C * Real.exp (-c * s * ((j : ℝ) + 1))) := by
  obtain ⟨c, A, hc, hA, hK⟩ := exists_extendedKernel_exp_bound 0 0
  let B := A / (2 * c)
  let f (k : ℕ) := (Real.sqrt k * B) ^ k / (k.factorial : ℝ)
  let C := ∑' k, f k
  have hB : 0 ≤ B := by unfold B; positivity
  have hf : Summable f := summable_fredholmMajorant hB
  have hNonneg (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  have hC : 0 ≤ C := tsum_nonneg hNonneg
  refine ⟨2 * c, C, by positivity, hC, fun {μ} hμ t s j => ?_⟩
  letI : IsProbabilityMeasure μ := hμ.1
  let k := j + 1
  let A' := A * Real.exp (-2 * c * s)
  have hA' : 0 ≤ A' := by unfold A'; positivity
  have hShift (x y : ℝ) :
      |airyKernel (s + x) (s + y)| ≤ A' * Real.exp (-c * (x + y)) := by
    have h := hK (s + x) (s + y)
    rw [extendedKernel_same_time] at h
    calc
      _ ≤ A * Real.exp (-c * (s + x + (s + y))) := h
      _ = _ := by
        unfold A'
        rw [show -c * (s + x + (s + y)) = -2 * c * s + -c * (x + y) by ring, Real.exp_add, ← mul_assoc]
  have hd := norm_integral_shiftedAiryTupleDet_le hc hA' s k hShift
  rw [shiftedAiryTupleDet_integral_eq_correlation t s k, Real.norm_eq_abs] at hd
  have hm := measureReal_rank_above_le_factorialCorrelation hμ t s j
  change μ.real {L | s < L j t} ≤
    regionCorrelationIntegral ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s)) k /
      (k.factorial : ℝ) at hm
  have hb : μ.real {L | s < L j t} ≤ f k * Real.exp (-(2 * c) * s * ((j : ℝ) + 1)) := by
    refine hm.trans ?_
    have hDen : 0 ≤ (k.factorial : ℝ) := by positivity
    calc
      _ ≤ (Real.sqrt k * (A' / (2 * c))) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right ((le_abs_self _).trans hd) hDen
      _ = _ := by
        unfold f B A'
        have hMul : Real.sqrt k * (A * Real.exp (-2 * c * s) / (2 * c)) =
            (Real.sqrt k * (A / (2 * c))) * Real.exp (-(2 * c) * s) := by
          simp only [neg_mul]
          ring
        rw [hMul, mul_pow, ← Real.exp_nat_mul]
        have hExp : (k : ℝ) * (-(2 * c) * s) = -(2 * c) * s * ((j : ℝ) + 1) := by
          unfold k
          push_cast
          ring
        rw [hExp]
        ring
  have h := hb.trans (mul_le_mul_of_nonneg_right (hf.le_tsum k (fun i _ => hNonneg i)) (Real.exp_nonneg _))
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {L | s < L j t})]
  exact ENNReal.ofReal_le_ofReal h

theorem one_le_airyClassicalDepth (j : ℕ) : 1 ≤ airyClassicalDepth j := by
  unfold airyClassicalDepth
  apply Real.one_le_rpow _ (by norm_num)
  have hJ : 1 ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hC : 1 ≤ 3 * Real.pi / 2 := by linarith [Real.two_le_pi]
  simpa only [one_mul] using mul_le_mul hC hJ (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 ≤ 3 * Real.pi / 2)

private theorem log_one_add_le_linear {ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ ε * u + ε + |Real.log ε| := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hε (by linarith : 0 < 1 + u))
  rw [Real.log_mul hε.ne' (by linarith : 1 + u ≠ 0)] at h
  linarith [neg_le_abs (Real.log ε)]

set_option maxHeartbeats 1000000 in
/-- Fixed-time Airy rigidity on the inverse-square-root location scale, uniformly
in the rank, time, and all deviations above a logarithmic threshold. -/
theorem airyRankDeviation_exponential :
    ∃ B C c : ℝ, 0 < B ∧ 0 ≤ C ∧ 0 < c ∧ ∀ {μ : Measure Ensemble}, IsStationaryAiryLaw μ →
      ∀ (t : ℝ) (j : ℕ) (u : ℝ), B * (1 + Real.log (airyClassicalDepth j)) ≤ u →
        μ {L | u / Real.sqrt (airyClassicalDepth j) < |L j t + airyClassicalDepth j|} ≤
          ENNReal.ofReal (C * Real.exp (-c * u)) := by
  obtain ⟨A, hA, hMean⟩ := airyCountAbove_mean_estimate
  obtain ⟨V, hV, hVar⟩ := airyCountAbove_variance_log_bound
  obtain ⟨c₀, K, hc₀, hK, hPositive⟩ := airyRank_above_exp_positive
  let α := airyMeanCoefficient
  have hα : 0 < α := airyMeanCoefficient_pos
  let ε := α / (8 * (V + 1))
  have hε : 0 < ε := by unfold ε; positivity
  let D := A + 1 + V * (2 + ε + |Real.log ε|)
  let B := 16 + 16 * D / α
  let c := min (α / 16) (c₀ * α / 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hAD : A ≤ D := by
    unfold D
    linarith [mul_nonneg hV (by positivity : 0 ≤ 2 + ε + |Real.log ε|)]
  have hVD : V ≤ D := by
    unfold D
    linarith [mul_nonneg hV (by positivity : 0 ≤ 1 + ε + |Real.log ε|)]
  have hBp : 0 < B := by unfold B; positivity
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨B, 4 + K, c, hBp, by positivity, hc, fun {μ} hμ t j u hBu => ?_⟩
  let q := airyClassicalDepth j
  let δ := u / Real.sqrt q
  let J := (j : ℝ) + 1
  have hq₁ : 1 ≤ q := one_le_airyClassicalDepth j
  have hq := airyClassicalDepth_pos j
  have hs := Real.sqrt_pos.2 hq
  have hs₁ : 1 ≤ Real.sqrt q := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq₁
  have hqLog : 0 ≤ Real.log q := Real.log_nonneg hq₁
  have hqLog₁ : 1 ≤ 1 + Real.log q := by linarith
  have hu₁ : 16 ≤ u := by
    have hb : 16 ≤ B := le_add_of_nonneg_right (by positivity)
    exact (hb.trans (le_mul_of_one_le_right hBp.le hqLog₁)).trans hBu
  have hu : 0 < u := by linarith
  have hδ := div_pos hu hs
  have hU : δ * Real.sqrt q = u := div_mul_cancel₀ _ hs.ne'
  have hDepth : α * (q * Real.sqrt q) = J := airyClassicalDepth_mean j
  have hD_log : D * (1 + Real.log q) ≤ α * u / 16 := by
    have hBL : 16 * D / α ≤ B := by unfold B; linarith
    have h := (mul_le_mul_of_nonneg_right hBL (by positivity : 0 ≤ 1 + Real.log q)).trans hBu
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    have he := mul_le_mul_of_nonneg_left h hα.le
    have he' : α * (16 * D / α * (1 + Real.log q)) = D * (1 + Real.log q) * 16 := by
      field_simp
    rwa [he'] at he
  have hD_u : D ≤ α * u / 16 :=
    (le_mul_of_one_le_right hD hqLog₁).trans hD_log
  have hExpCmp (r : ℝ) (hr : c ≤ r) :
      Real.exp (-r * u) ≤ Real.exp (-c * u) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hr hu.le)
  have hLower : μ {L | L j t ≤ -(q + δ)} ≤ ENNReal.ofReal (2 * Real.exp (-c * u)) := by
    let X := q + δ
    let r := α * u / 2
    have hX : 2 ≤ X := by
      by_cases hq₂ : 2 ≤ q
      · exact hq₂.trans (le_add_of_nonneg_right hδ.le)
      · have hs₂ : Real.sqrt q ≤ 2 := by
          calc
            _ ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt (by linarith)
            _ = _ := by convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1; norm_num
        have h := mul_le_mul_of_nonneg_left hs₂ hδ.le
        rw [hU] at h
        unfold X
        linarith
    have hXp : 0 < X := by linarith
    have hMeanLow : J + α * u ≤ α * (X * Real.sqrt X) := by
      have hS : Real.sqrt q ≤ Real.sqrt X := Real.sqrt_le_sqrt (le_add_of_nonneg_right hδ.le)
      calc
        _ = α * (X * Real.sqrt q) := by unfold X; rw [← hDepth, ← hU]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hXp.le) hα.le
    have hM := hMean hμ t X (by linarith)
    rw [rpow_three_halves _ hXp] at hM
    change |(∫ L, (airyCountAbove t (-X) L).toReal ∂μ) - α * (X * Real.sqrt X)| ≤ A at hM
    have hN : (j : ℝ) + r ≤ ∫ L, (airyCountAbove t (-X) L).toReal ∂μ := by
      unfold r J at *
      linarith only [(abs_le.mp hM).1, hMeanLow, hAD, hD_u, mul_nonneg hα.le hu.le]
    have hXlog : Real.log X ≤ Real.log q + Real.log (1 + u) := by
      have hδu : δ ≤ u := div_le_self hu.le hs₁
      have hl : X ≤ q * (1 + u) := by
        unfold X
        nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) hu.le]
      exact (Real.log_le_log hXp hl).trans_eq (Real.log_mul hq.ne' (by positivity))
    have hVε : V * ε ≤ α / 8 := by
      unfold ε
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < 8 * (V + 1) by positivity)).2
      nlinarith
    have hVlog : V * (1 + Real.log X) ≤ α * u / 4 := by
      have hLog := log_one_add_le_linear hε hu.le
      have hConst : V * (1 + Real.log q + ε + |Real.log ε|) ≤ D * (1 + Real.log q) := by
        have hAux : 1 + Real.log q + ε + |Real.log ε| ≤
            (2 + ε + |Real.log ε|) * (1 + Real.log q) := by
          nlinarith only [hqLog, mul_nonneg hε.le hqLog,
            mul_nonneg (abs_nonneg (Real.log ε)) hqLog]
        have hD' : V * (2 + ε + |Real.log ε|) ≤ D := by unfold D; linarith
        calc
          _ ≤ V * ((2 + ε + |Real.log ε|) * (1 + Real.log q)) :=
            mul_le_mul_of_nonneg_left hAux hV
          _ = (V * (2 + ε + |Real.log ε|)) * (1 + Real.log q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hD' (by positivity)
      calc
        _ ≤ V * (1 + Real.log q + (ε * u + ε + |Real.log ε|)) :=
          mul_le_mul_of_nonneg_left (by linarith) hV
        _ ≤ D * (1 + Real.log q) + (V * ε) * u := by nlinarith only [hConst]
        _ ≤ α * u / 4 := by nlinarith only [hD_log,
          mul_le_mul_of_nonneg_right hVε hu.le, mul_nonneg hα.le hu.le]
    have hTail := (measure_rank_le_le_countDeviation hμ t (-X) j r hN).trans
      (airyCountAbove_exponential_deviation hμ t (-X) r)
    refine hTail.trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Real.exp_le_exp.mpr ?_).trans (hExpCmp (α / 16) (min_le_left _ _))
    have h := (hVar hμ t X hX).trans hVlog
    unfold r
    linarith only [h, mul_nonneg hα.le hu.le]
  have hUpper : μ {L | -q + δ < L j t} ≤ ENNReal.ofReal ((2 + K) * Real.exp (-c * u)) := by
    by_cases hδM : δ ≤ 2 * q
    · let e := min δ (q / 2)
      let X := q - e
      let r := α * u / 8
      have hq₄ : 4 ≤ q := by
        by_contra! h
        have hs₂ : Real.sqrt q ≤ 2 := by
          calc
            _ ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt h.le
            _ = _ := by convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1; norm_num
        have hU' : u ≤ (2 * q) * 2 := hU ▸
          mul_le_mul hδM hs₂ hs.le (by positivity)
        linarith
      have he : 0 ≤ e := le_min hδ.le (by positivity)
      have he₄ : δ / 4 ≤ e := le_min (by linarith) (by linarith)
      have hEs : u / 4 ≤ e * Real.sqrt q := by
        have h := mul_le_mul_of_nonneg_right he₄ hs.le
        rwa [div_mul_eq_mul_div, hU] at h
      have hX : 2 ≤ X := by
        unfold X
        linarith [(min_le_right δ (q / 2))]
      have hXp : 0 < X := by linarith
      have hXq : X ≤ q := sub_le_self q he
      have hMeanUp : α * (X * Real.sqrt X) ≤ J - α * u / 4 := by
        calc
          _ ≤ α * (X * Real.sqrt q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXq) hXp.le) hα.le
          _ = J - α * (e * Real.sqrt q) := by unfold X; rw [← hDepth]; ring
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hEs hα.le]
      have hM := hMean hμ t X (by linarith)
      rw [rpow_three_halves _ hXp] at hM
      change |(∫ L, (airyCountAbove t (-X) L).toReal ∂μ) - α * (X * Real.sqrt X)| ≤ A at hM
      have hN : (∫ L, (airyCountAbove t (-X) L).toReal ∂μ) + r ≤ (j : ℝ) + 1 := by
        unfold r
        change _ ≤ J
        linarith only [(abs_le.mp hM).2, hMeanUp, hAD, hD_u, mul_nonneg hα.le hu.le]
      have hS : {L : Ensemble | -q + δ < L j t} ⊆ {L : Ensemble | -X < L j t} := by
        intro L hL
        change -X < L j t
        change -q + δ < L j t at hL
        unfold X
        linarith [min_le_left δ (q / 2)]
      have hTail := ((measure_mono hS).trans (measure_rank_above_le_countDeviation hμ t (-X) j r hN)).trans
        (airyCountAbove_exponential_deviation hμ t (-X) r)
      refine hTail.trans (ENNReal.ofReal_le_ofReal ?_)
      have hVlog : V * (1 + Real.log X) ≤ α * u / 16 := by
        calc
          _ ≤ V * (1 + Real.log q) := mul_le_mul_of_nonneg_left (by
            linarith [Real.log_le_log hXp hXq]) hV
          _ ≤ D * (1 + Real.log q) := mul_le_mul_of_nonneg_right hVD (by positivity)
          _ ≤ _ := hD_log
      have hVcount := (hVar hμ t X hX).trans hVlog
      calc
        _ ≤ 2 * Real.exp (-(α / 16) * u) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
          unfold r
          linarith only [hVcount]
        _ ≤ 2 * Real.exp (-c * u) := mul_le_mul_of_nonneg_left
          (hExpCmp (α / 16) (min_le_left _ _)) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    · have hδR : δ / 2 ≤ -q + δ := by linarith
      have hNJ : 0 ≤ J := by unfold J; positivity
      have hPos := hPositive hμ t (-q + δ) j
      refine hPos.trans (ENNReal.ofReal_le_ofReal ?_)
      have hKappa : c₀ * α / 2 * u ≤ c₀ * (-q + δ) * J := by
        have hEq : δ * J = α * q * u := by
          rw [← hDepth, ← hU]
          ring
        have h := mul_le_mul_of_nonneg_right hδR hNJ
        have h' : α * u ≤ α * q * u :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hα.le hq₁) hu.le
        nlinarith only [mul_le_mul_of_nonneg_left h hc₀.le, mul_le_mul_of_nonneg_left h' hc₀.le, hEq,
          congrArg (c₀ * ·) hEq]
      calc
        _ ≤ K * Real.exp (-(c₀ * α / 2) * u) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) hK
        _ ≤ K * Real.exp (-c * u) := mul_le_mul_of_nonneg_left
          (hExpCmp (c₀ * α / 2) (min_le_right _ _)) hK
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have hSub : {L : Ensemble | δ < |L j t + q|} ⊆
      {L : Ensemble | -q + δ < L j t} ∪ {L : Ensemble | L j t ≤ -(q + δ)} := by
    intro L hL
    change δ < |L j t + q| at hL
    rcases lt_abs.mp hL with h | h
    · exact Or.inl (by change -q + δ < L j t; linarith only [h])
    · exact Or.inr (by change L j t ≤ -(q + δ); linarith only [h])
  have h := ((measure_mono hSub).trans (measure_union_le _ _)).trans (add_le_add hUpper hLower)
  change μ {L | δ < |L j t + q|} ≤ _
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem sqrt_airyClassicalDepth (j : ℕ) :
    Real.sqrt (airyClassicalDepth j) =
      (3 * Real.pi / 2) ^ (1 / 3 : ℝ) * ((j : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  unfold airyClassicalDepth
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num,
    Real.mul_rpow (by positivity) (by positivity)]

private theorem one_add_log_airyClassicalDepth_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, 1 + Real.log (airyClassicalDepth j) ≤ D * Real.log ((j : ℝ) + 2) := by
  let a := 3 * Real.pi / 2
  let L := 1 + (2 / 3) * Real.log a
  have ha : 1 ≤ a := by unfold a; linarith [Real.two_le_pi]
  have hap : 0 < a := zero_lt_one.trans_le ha
  have hL : 0 < L := by
    unfold L
    have h := Real.log_nonneg ha
    positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨L / Real.log 2 + 1, by positivity, fun j => ?_⟩
  have hcast : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hp : 0 < (j : ℝ) + 1 := by positivity
  have hLog₂ : Real.log 2 ≤ Real.log ((j : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog := Real.log_le_log hp (by linarith : (j : ℝ) + 1 ≤ (j : ℝ) + 2)
  have hExact : 1 + Real.log (airyClassicalDepth j) =
      L + (2 / 3) * Real.log ((j : ℝ) + 1) := by
    change 1 + Real.log ((a * ((j : ℝ) + 1)) ^ (2 / 3 : ℝ)) = _
    rw [Real.log_rpow (mul_pos hap hp), Real.log_mul hap.ne' hp.ne']
    unfold L
    ring
  rw [hExact]
  have ha' : L ≤ (L / Real.log 2) * Real.log ((j : ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_left hLog₂ (div_nonneg hL.le h2.le)
    rwa [div_mul_cancel₀ _ h2.ne'] at h
  have hb' : (2 / 3 : ℝ) * Real.log ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 2) := by
    have h := Real.log_nonneg (show 1 ≤ (j : ℝ) + 1 by linarith)
    linarith
  rw [add_mul, one_mul]
  exact add_le_add ha' hb'

/-- Fixed-time rank rigidity in the paper's (u(j+1)^{-1/3}) normalization. -/
theorem airyRankDeviation_exponential_rankScale :
    ∃ B C c : ℝ, 0 < B ∧ 0 ≤ C ∧ 0 < c ∧ ∀ {μ : Measure Ensemble}, IsStationaryAiryLaw μ →
      ∀ (t : ℝ) (j : ℕ) (u : ℝ), B * Real.log ((j : ℝ) + 2) ≤ u →
        μ {L | u * ((j : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ |L j t + airyClassicalDepth j|} ≤
          ENNReal.ofReal (C * Real.exp (-c * u)) := by
  obtain ⟨B, C, c, hB, hC, hc, h⟩ := airyRankDeviation_exponential
  obtain ⟨D, hD, hLog⟩ := one_add_log_airyClassicalDepth_bound
  let κ := (3 * Real.pi / 2) ^ (1 / 3 : ℝ)
  have hκ : 0 < κ := by unfold κ; positivity
  let B' := 2 * B * D / κ
  let c' := c * κ / 2
  have hB' : 0 < B' := by unfold B'; positivity
  have hc' : 0 < c' := by unfold c'; positivity
  refine ⟨B', C, c', hB', hC, hc', fun {μ} hμ t j u hu => ?_⟩
  let v := κ * u / 2
  have hpos : 0 < u :=
    (mul_pos hB' (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]))).trans_le hu
  have hv : B * (1 + Real.log (airyClassicalDepth j)) ≤ v := by
    have h1 := mul_le_mul_of_nonneg_left (hLog j) hB.le
    have h2 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ κ / 2)
    have hCalc : (κ / 2) * (B' * Real.log ((j : ℝ) + 2)) = B * (D * Real.log ((j : ℝ) + 2)) := by
      unfold B'
      field_simp
    rw [hCalc] at h2
    exact h1.trans (h2.trans_eq (by unfold v; ring))
  have hScale : v / Real.sqrt (airyClassicalDepth j) =
      (u / 2) * ((j : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
    rw [sqrt_airyClassicalDepth, Real.rpow_neg (by positivity)]
    change (κ * u / 2) / (κ * ((j : ℝ) + 1) ^ (1 / 3 : ℝ)) = _
    have hj : 0 < ((j : ℝ) + 1) ^ (1 / 3 : ℝ) := by positivity
    field_simp
  have hSub : {L : Ensemble | u * ((j : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ |L j t + airyClassicalDepth j|} ⊆
      {L : Ensemble | v / Real.sqrt (airyClassicalDepth j) < |L j t + airyClassicalDepth j|} := by
    intro L hL
    change v / Real.sqrt (airyClassicalDepth j) < |L j t + airyClassicalDepth j|
    rw [hScale]
    exact (mul_lt_mul_of_pos_right (half_lt_self hpos) (by positivity)).trans_le hL
  refine ((measure_mono hSub).trans (h hμ t j v hv)).trans_eq ?_
  rw [show -c * v = -c' * u by unfold v c'; ring]

end

end AggarwalHuang
