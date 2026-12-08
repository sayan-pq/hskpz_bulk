import SixVertexJams.ArcticFluctuationTails
import SixVertexJams.TopLineIntervalGeometry
import SixVertexJams.IntervalLowerTail

namespace SixVertexJams.WindowLowerTail

open Set Spectral Filter
open scoped Topology

noncomputable section

private theorem outerInterpolation_le_affine {N : ℕ} (σ : Configuration N) {r a v : ℝ}
    (hr : 0 ≤ r) (hL : (outerPosition σ ⌊r⌋₊ : ℝ) ≤ a + v * (⌊r⌋₊ : ℝ))
    (hR : (outerPosition σ (⌊r⌋₊ + 1) : ℝ) ≤ a + v * ((⌊r⌋₊ + 1 : ℕ) : ℝ)) :
    outerInterpolation σ r ≤ a + v * r := by
  let θ := r - (⌊r⌋₊ : ℝ)
  have hθ := bracket_weight hr
  change (1 - θ) * (outerPosition σ ⌊r⌋₊ : ℝ) +
      θ * (outerPosition σ (⌊r⌋₊ + 1) : ℝ) ≤ _
  have h := add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left hR hθ.1)
  refine h.trans_eq ?_
  push_cast
  ring

private theorem affine_le_outerInterpolation {N : ℕ} (σ : Configuration N) {r a v : ℝ}
    (hr : 0 ≤ r) (hL : a + v * (⌊r⌋₊ : ℝ) ≤ (outerPosition σ ⌊r⌋₊ : ℝ))
    (hR : a + v * ((⌊r⌋₊ + 1 : ℕ) : ℝ) ≤ (outerPosition σ (⌊r⌋₊ + 1) : ℝ)) :
    a + v * r ≤ outerInterpolation σ r := by
  let θ := r - (⌊r⌋₊ : ℝ)
  have hθ := bracket_weight hr
  change _ ≤ (1 - θ) * (outerPosition σ ⌊r⌋₊ : ℝ) +
      θ * (outerPosition σ (⌊r⌋₊ + 1) : ℝ)
  have h := add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left hR hθ.1)
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

/-- The event that the rescaled first curve leaves the indicated vertical
range at some time in a compact interval. -/
def topCompactDeviation (P : Parameters) {n : ℕ} (u T M : ℝ)
    (σ : Configuration (n + 1)) : Prop :=
  ∃ t : ℝ, |t| ≤ T ∧ M < |topScaledLine P σ u t|

set_option maxHeartbeats 750000 in
/-- Lemma 5.10 for the actual interpolated first curve. It gives a uniform
eventual exponential bound for every compact interval of rescaled times. -/
theorem exists_topCompactDeviation_tail (P : Parameters) {u₀ u₁ T : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) :
    ∃ C > 0, ∃ c > 0, ∃ D > 0, ∃ Q₀ > 0,
      ∀ (n : ℕ) (u M : ℝ), u ∈ Icc u₀ u₁ → 1 ≤ M →
        Q₀ ≤ (n + 1 : ℝ) ^ (1 / 3 : ℝ) →
        probabilityOnConfigurations P.weights (topCompactDeviation (n := n) P u T (M + D)) ≤
          C * Real.exp (-c * M) := by
  let χ := arcticPhaseScale P
  let v := stepMean P.weights
  have hχC : ContinuousOn χ (Icc u₀ u₁) :=
    fun u hu => (continuousAt_arcticPhaseScale P (hu₀.trans_le hu.1)).continuousWithinAt
  obtain ⟨w, hw, hχmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hU) hχC
  let m := χ w
  have hm : 0 < m := arcticPhaseScale_pos P (hu₀.trans_le hw.1)
  have hV : AntitoneOn v (Ioi 0) :=
    (rowSlope_strictAntiOn (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2)).antitoneOn
  let α := v u₁
  let β := v u₀
  have hα : 0 < α := rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2)
    (hu₀.trans_le hU)
  let L₀ := 2 / α
  have hL₀ : 0 < L₀ := by positivity
  obtain ⟨K, hK, Qg, hQg, hGeom⟩ := exists_topLineInterval P hu₀ hU hT hL₀
  obtain ⟨Cp, hCp, cp, hcp, hPoint⟩ := exists_arctic_topScaledLine_pointTail P hu₀ hU
  obtain ⟨Qp, hQp, hPoint'⟩ := hPoint (T + 2) (by positivity)
  obtain ⟨Cb, hCb, cb, hcb, hBridge⟩ := exists_intervalBelowLine_tail_of_endpoints P.weights
    P.weights_admissible hα (β := β)
  obtain ⟨κ, Ce, ce, hκ, hCe, hce, hEnv⟩ := Probe.arcticEnvelopeHeight_tail P hu₀ hU
  let J := (T + 2) ^ 2 + 2
  let D := J + 1 / m
  let e := min ((m / 4) ^ 2 / K) (m / 4)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  let c := min (min (cp / 8) (cb * e)) (ce * m * Real.sqrt m)
  have hc : 0 < c := lt_min (lt_min (by positivity) (mul_pos hcb he)) (by positivity)
  let Q₀ := max 1 (max Qg Qp)
  refine ⟨2 * Cp + Cb + Ce, by positivity, c, hc, D, by positivity, Q₀, by positivity, ?_⟩
  intro n u M hu hM hLarge
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  have hQ : 1 ≤ Q := (le_max_left _ _).trans hLarge
  have hQp' : Qp ≤ Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hLarge
  obtain ⟨I⟩ := hGeom n u hu (((le_max_left _ _).trans (le_max_right _ _)).trans hLarge)
  have huPos : 0 < u := hu₀.trans_le hu.1
  have hmχ : m ≤ χ u := hχmin hu
  have hχ : 0 < χ u := hm.trans_le hmχ
  have hv : v u ∈ Icc α β := ⟨hV huPos (hu₀.trans_le hU) hu.2, hV hu₀ huPos hu.1⟩
  have hd : 0 < χ u * Q := by positivity
  have hD : 0 < D := by positivity
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let a₀ := N * curveAbscissaAtTilt P u - v u * (N * curveHeightAtTilt P u)
  have hAff (r : ℝ) : Probe.discreteArcticTangent P n u r = a₀ + v u * r := by
    unfold Probe.discreteArcticTangent
    dsimp only [a₀, N, v]
    ring
  let a := a₀ - χ u * Q * (J + M / 4)
  let z := (m / 4) * M * Q
  have hz : 0 ≤ z := by positivity
  have hLong : 1 / (((I.right - I.left : ℕ) : ℝ)) ≤ α / 2 := by
    have hN' : 0 < ((I.right - I.left : ℕ) : ℝ) := hL₀.trans_le I.long
    apply (div_le_iff₀ hN').mpr
    have h := (div_le_iff₀ hα).mp I.long
    linarith only [h]
  let badL (σ : Configuration (n + 1)) :=
    (outerPosition σ I.left : ℝ) < a + v u * I.left
  let badR (σ : Configuration (n + 1)) :=
    (outerPosition σ I.right : ℝ) < a + v u * I.right
  let badB := intervalBelowLine (N := n + 1) I.left I.right (a - 1 - z) (v u)
  let badE (σ : Configuration (n + 1)) := m * M < Probe.arcticEnvelopeHeight P u κ σ
  have hPt (k : ℕ) (ht : |topScaledTimeAtRow P n u k| ≤ T + 2) :
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        (outerPosition σ k : ℝ) < a + v u * k) ≤
          Cp * Real.exp (-cp * ((M / 4) * Real.sqrt (M / 4))) := by
    let t := topScaledTimeAtRow P n u k
    refine (probabilityOnConfigurations_mono P.weights
      (F := fun σ : Configuration (n + 1) => M / 4 + 2 < |topScaledLine P σ u t + t ^ 2|) ?_).trans
      (hPoint' n u t (M / 4) hu ht (by positivity) hQp')
    intro σ hσ
    rw [topScaledLine_at_integer P σ huPos, hAff]
    have hlow : ((outerPosition σ k : ℝ) - (a₀ + v u * k)) / (χ u * Q) < -(J + M / 4) :=
      (div_lt_iff₀ hd).mpr (by dsimp only [a] at hσ; nlinarith only [hσ])
    have htSq := (sq_le_sq₀ (abs_nonneg t) (by positivity : 0 ≤ T + 2)).mpr ht
    rw [sq_abs] at htSq
    exact (show M / 4 + 2 < -(((outerPosition σ k : ℝ) - (a₀ + v u * k)) / (χ u * Q) + t ^ 2)
      by linarith only [hlow, htSq, show J = (T + 2) ^ 2 + 2 from rfl]).trans_le (neg_le_abs _)
  have hBL := hPt I.left I.left_time
  have hBR := hPt I.right I.right_time
  have hEnv' : probabilityOnConfigurations P.weights badE ≤ Ce * Real.exp (-ce * ((m * M) * Real.sqrt (m * M))) := by
    classical
    have h := hEnv n u (m * M) hu (by positivity)
    rw [← mul_sqrt_eq_rpow_three_halves (show 0 ≤ m * M by positivity)] at h
    simpa only [Probe.configurationEventMass, probabilityOnConfigurations_eq_sum, badE, Set.mem_setOf_eq] using h
  have hLocal : probabilityOnConfigurations P.weights (topCompactDeviation (n := n) P u T (M + D)) ≤
      probabilityOnConfigurations P.weights (fun σ => badB σ ∨ badE σ) := by
    apply probabilityOnConfigurations_mono P.weights
    intro σ hσ
    by_contra! hGood
    obtain ⟨t, ht, hFail⟩ := hσ
    rw [topScaledLine_eq_tangent, hAff] at hFail
    let r := topScaledRow P n u t
    let s := ⌊r⌋₊
    obtain ⟨hs, ht'⟩ := I.brackets t ht
    have hr : 0 ≤ r := by
      by_contra! h
      have hh := Nat.floor_of_nonpos h.le
      have hs' : I.left ≤ s := hs
      dsimp only [s] at hs'
      rw [hh] at hs'
      exact (Nat.not_le_of_gt I.left_pos) hs'
    have hIn (k : ℕ) (hK : k = s ∨ k = s + 1) : k ∈ Finset.Icc I.left I.right := by
      apply Finset.mem_Icc.mpr
      change I.left ≤ s at hs
      change s + 1 ≤ I.right at ht'
      rcases hK with rfl | rfl <;> omega
    have hLower (k : ℕ) (hK : k ∈ Finset.Icc I.left I.right) :
        (a - 1 - z) + v u * k ≤ (outerPosition σ k : ℝ) :=
      le_of_not_gt (fun h => hGood.1 ⟨k, hK, h⟩)
    have hlo := affine_le_outerInterpolation σ hr (hLower s (hIn _ (Or.inl rfl))) (hLower (s + 1) (hIn _ (Or.inr rfl)))
    have hScaleLow : -(M + D) * (χ u * Q) ≤ a - 1 - z - a₀ := by
      have h₁ := mul_le_mul_of_nonneg_right hmχ (show 0 ≤ Q from (zero_le_one.trans hQ))
      have h₂ : 1 ≤ χ u * Q / m := (le_div_iff₀ hm).mpr (by
        have h₃ := mul_le_mul_of_nonneg_left hQ hm.le
        nlinarith only [h₁, h₃])
      have h₃ := mul_le_mul_of_nonneg_right h₁ hM0
      dsimp only [D, a, z]
      rw [div_eq_mul_inv] at h₂ ⊢
      nlinarith only [h₂, h₃, mul_nonneg hd.le hM0]
    have hUpper (k : ℕ) (hK : k ∈ Finset.Icc I.left I.right) :
        (outerPosition σ k : ℝ) ≤ (a₀ + Q * (m * M)) + v u * k := by
      obtain ⟨hkL, hkR⟩ := Finset.mem_Icc.mp hK
      have hk0 := I.left_pos.trans_le hkL
      have hk1 := hkR.trans I.right_le
      let i : Fin (n + 1) := ⟨k - 1, by omega⟩
      have hi : i.val + 1 = k := Nat.sub_add_cancel hk0
      have hPos := outerPosition_eq_exitPosition σ i
      rw [hi] at hPos
      have hEnvK := Probe.arcticEnvelopeHeight_bounds P u κ σ i
      rw [hAff, ← hPos] at hEnvK
      have hSq : 0 ≤ κ * ((i.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) ^ 2 / (n + 1 : ℝ) :=
        by positivity
      have hIdx : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i.val ≤ k by omega)
      have hScale := mul_le_mul_of_nonneg_left (le_of_not_gt hGood.2) (show 0 ≤ Q from zero_le_one.trans hQ)
      exact (by linarith only [hEnvK, hSq, hScale, mul_le_mul_of_nonneg_left hIdx (hα.le.trans hv.1)])
    have hhi := outerInterpolation_le_affine σ hr (hUpper s (hIn _ (Or.inl rfl))) (hUpper (s + 1) (hIn _ (Or.inr rfl)))
    have hScaleHi : Q * (m * M) ≤ (M + D) * (χ u * Q) := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmχ hM0)
        (show 0 ≤ Q from zero_le_one.trans hQ), mul_nonneg hD.le hd.le]
    have hBound : |(outerInterpolation σ r - (a₀ + v u * r)) / (χ u * Q)| ≤ M + D := by
      rw [abs_le]
      refine ⟨(le_div_iff₀ hd).mpr (by linarith only [hlo, hScaleLow]),
        (div_le_iff₀ hd).mpr (by linarith only [hhi, hScaleHi])⟩
    exact (not_lt_of_ge hBound) hFail
  have hBridge' := hBridge I.left I.right a (v u) z I.left_pos I.wide I.right_le hz hv hLong
  have hMin : e * M ≤ min (z ^ 2 / ((I.right - I.left : ℕ) : ℝ)) z := by
    have hp : 0 < ((I.right - I.left : ℕ) : ℝ) := hL₀.trans_le I.long
    apply le_min
    · apply (le_div_iff₀ hp).mpr
      have hM2 : M ≤ M ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hM hM0]
      calc
        _ ≤ e * M * (K * Q ^ 2) := mul_le_mul_of_nonneg_left I.length_le (by positivity)
        _ ≤ ((m / 4) ^ 2 / K) * M ^ 2 * (K * Q ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (min_le_left _ _) hM2 hM0 (by positivity)) (by positivity)
        _ = _ := by dsimp only [z]; field_simp
    · calc
        _ ≤ (m / 4) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0
        _ ≤ z := by simpa only [one_mul, mul_one] using
            mul_le_mul_of_nonneg_left hQ (show 0 ≤ (m / 4) * M by positivity)
  have hPointExp : -cp * ((M / 4) * Real.sqrt (M / 4)) ≤ -c * M := by
    have hR : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
    rw [Real.sqrt_div hM0, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h₁ := mul_le_mul_of_nonneg_right hR (show 0 ≤ M from hM0)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ cp / 8 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _) :
      c ≤ cp / 8) hM0
    linarith only [h₂, h₃]
  have hBridgeExp : -cb * min (z ^ 2 / ((I.right - I.left : ℕ) : ℝ)) z ≤ -c * M := by
    have hh := mul_le_mul_of_nonpos_left hMin (neg_nonpos.mpr hcb.le)
    have hle : c ≤ cb * e := (min_le_left _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right (neg_le_neg hle) hM0
    nlinarith only [hh, hmul]
  have hEnvExp : -ce * ((m * M) * Real.sqrt (m * M)) ≤ -c * M := by
    have hR : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
    rw [Real.sqrt_mul hm.le]
    have h₁ := mul_le_mul_of_nonneg_right hR hM0
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ce * m * Real.sqrt m by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (show c ≤ ce * m * Real.sqrt m from min_le_right _ _) hM0
    nlinarith only [h₂, h₃]
  refine hLocal.trans ((probabilityOnConfigurations_or_le P.weights badB badE).trans ?_)
  have hB := hBridge'.trans (add_le_add (probabilityOnConfigurations_or_le P.weights badL badR)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBridgeExp) hCb.le))
  have hE := hEnv'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEnvExp) hCe.le)
  have hL := hBL.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hPointExp) hCp.le)
  have hR := hBR.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hPointExp) hCp.le)
  linarith only [hB, hE, hL, hR]

/-- Tightness of the compact-interval maximum in Lemma 5.10. -/
theorem topCompactDeviation_tight (P : Parameters) {u₀ u₁ T : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ H > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      probabilityOnConfigurations P.weights (topCompactDeviation (n := n) P u T H) < ε := by
  obtain ⟨C, hC, c, hc, D, hD, Q₀, hQ₀, hTail⟩ := exists_topCompactDeviation_tail P hu₀ hU hT
  have hExp : Tendsto (fun M : ℝ => C * Real.exp (-c * M)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    simpa only [Real.rpow_zero, one_mul, mul_zero] using tendsto_const_nhds.mul h
  have hM : ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ C * Real.exp (-c * M) < ε :=
    (eventually_ge_atTop 1).and ((tendsto_order.mp hExp).2 ε hε)
  obtain ⟨M, hM, hErr⟩ := hM.exists
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M + D, by positivity, ?_⟩
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have hQ : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN
  filter_upwards [hQ.eventually_ge_atTop Q₀] with n hn
  intro u hu
  exact (hTail n u M hu hM hn).trans_lt hErr

end

end SixVertexJams.WindowLowerTail
