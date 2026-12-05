module

public import HalfSpaceKPZ.Polymer.BrownianMelonDysonEdge
public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
public import HalfSpaceKPZ.Polymer.BrownianMelonRectanglePath
public import HalfSpaceKPZ.Polymer.LineEnsembleLocalBandPenalty
import Mathlib.Data.Nat.Log

/-! # A time-local last-passage test for the Brownian melon entrance estimate -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Coarse Airy entrance localization follows if the actual Brownian melon
last-passage value typically drops after penalizing one window of time at
or below the crossing cutoff. Only ranks from zero through the selected
rank are affected, and the drop is uniformly bounded by the window length. -/
theorem airyEntrance_directional_growth_of_brownianMelon_localPenalty
    {c a₀ : ℝ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (hPenalty : ∀ x' ∈ Ioo (0:ℝ) a₀, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      let b := -c*sqrt (((n+1:ℕ):ℝ)/x')
      let s := standardAiryEdgeBrownianSource x' k
      (standardAiryEdgeBrownianMelonLaw k).toMeasure {f |
        lineEnsembleLastPassage f 0 k s 0 ≤
          lineEnsembleLastPassage (lineEnsembleLocalBandPenalty f 0 n (b-1) b 1) 0 k s 0} ≤ ε)
    {x : ℝ} (hx : 0 < x) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε := by
  apply airyEntrance_directional_growth_of_brownianMelon_coarseCrossing
    tendsto_standardAiryEdgeBrownianMelonLaw hc ha₀ _ hx
  intro x' hx' ε hε
  filter_upwards [hPenalty x' hx' ε hε] with n hn
  filter_upwards [hn,eventually_ge_atTop (n+1),
    (tendsto_standardAiryEdgeBrownianSource x').eventually_le_atBot 0] with k hk hN hs
  refine ⟨hs,?_⟩
  let b := -c*sqrt (((n+1:ℕ):ℝ)/x')
  have hb : b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _)
  have hRank : n+1+(k-(n+1)) = k := Nat.add_sub_of_le hN
  refine (measure_mono ?_).trans hk
  intro f hf
  have h := lineEnsembleLastPassage_localUpperPenalty_loss_pos_iff f 0 n (k-(n+1))
    (a := b-1) (b := b) (θ := 1) (by linarith) hb zero_lt_one hs
  rw [hRank,zero_add] at h
  have hf' : b < lineEnsembleReverseJumpTimes k (rightmostLineEnsembleGeodesic f 0 k hs) (n+1) := hf
  exact sub_nonpos.mp (le_of_not_gt (fun hPos ↦ hf'.not_ge (h.1 hPos).le))

/-- It is sufficient to check the clipped penalty loss at dyadic growing
ranks. Antitonicity in the rank fills in all intermediate ranks. -/
theorem airyEntrance_directional_growth_of_brownianMelon_dyadicLocalPenalty
    {c a₀ : ℝ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (hPenalty : ∀ x' ∈ Ioo (0:ℝ) a₀, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ k in atTop,
      let b := -c*sqrt (((2^j:ℕ):ℝ)/x')
      let s := standardAiryEdgeBrownianSource x' k
      (standardAiryEdgeBrownianMelonLaw k).toMeasure {f |
        lineEnsembleLastPassage f 0 k s 0 ≤
          lineEnsembleLastPassage (lineEnsembleLocalBandPenalty f 0 (2^j-1) (b-1) b 1) 0 k s 0} ≤ ε)
    {x : ℝ} (hx : 0 < x) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε := by
  refine airyEntrance_directional_growth_of_brownianMelon_coarseCrossing
    tendsto_standardAiryEdgeBrownianMelonLaw (half_pos hc) ha₀ ?_ hx
  intro x' hx' ε hε
  let j (n : ℕ) := Nat.log 2 (n+1)
  have hJ : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    filter_upwards [eventually_ge_atTop (2^i)] with n hn
    exact (Nat.le_log_iff_pow_le (by decide) (Nat.succ_ne_zero _)).mpr (hn.trans (Nat.le_succ n))
  filter_upwards [hJ.eventually (hPenalty x' hx' ε hε)] with n hn
  filter_upwards [hn,eventually_ge_atTop (n+1),
    (tendsto_standardAiryEdgeBrownianSource x').eventually_le_atBot 0] with k hk hk' hs
  refine ⟨hs,?_⟩
  let d : ℕ := 2^(j n)
  let b := -c*sqrt ((d:ℝ)/x')
  let B := -(c/2)*sqrt (((n+1:ℕ):ℝ)/x')
  have hd : 0 < d := by unfold d; positivity
  have hdN : d ≤ n+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hN₂ : n+1 < 2*d := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
    simpa only [d,j,Nat.succ_eq_add_one,pow_succ,mul_comm] using hh
  have hThreshold : b ≤ B := by
    have hN : ((n+1:ℕ):ℝ) ≤ 4*(d:ℝ) := by
      have h₂ : ((n+1:ℕ):ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hN₂.le
      have h₀ : 0 ≤ (d:ℝ) := by positivity
      linarith only [h₂,h₀]
    have hR := sqrt_le_sqrt (div_le_div_of_nonneg_right hN hx'.1.le)
    rw [mul_div_assoc,sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show sqrt (4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]] at hR
    unfold b B
    linarith only [mul_le_mul_of_nonneg_left hR (half_pos hc).le]
  have hb : b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _)
  have hD : d-1+1 = d := Nat.sub_add_cancel (Nat.succ_le_of_lt hd)
  have hkD : d ≤ k := hdN.trans hk'
  have hRank : (d-1)+1+(k-d) = k := by rw [hD,Nat.add_sub_of_le hkD]
  refine (measure_mono ?_).trans hk
  intro f hf
  let p := rightmostLineEnsembleGeodesic f 0 k hs
  have hM := antitone_lineEnsembleReverseJumpTimes
    (isGreatest_rightmostLineEnsembleGeodesic f 0 k hs).1.1.1
  have hf' : B < lineEnsembleReverseJumpTimes k p (n+1) := hf
  have hClock : b < lineEnsembleReverseJumpTimes k p d :=
    (hThreshold.trans_lt hf').trans_le (hM hdN)
  have h := lineEnsembleLastPassage_localUpperPenalty_loss_pos_iff f 0 (d-1) (k-d)
    (a := b-1) (b := b) (θ := 1) (by linarith) hb zero_lt_one hs
  rw [hRank,hD,zero_add] at h
  exact sub_nonpos.mp (le_of_not_gt (fun hPos ↦ hClock.not_ge (h.1 hPos).le))

end HalfSpaceKPZ.Polymer
