module

public import HalfSpaceKPZ.Polymer.AiryEntranceMelonMarginals
public import HalfSpaceKPZ.Polymer.BrownianMelonShiftedRectangle
public import HalfSpaceKPZ.Polymer.LineEnsembleCrossingRestriction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The remaining growing-depth Brownian melon crossing estimate -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- For actual rescaled Brownian melons the Airy directional increment
bound follows from convergence of the line laws and a one-sided crossing tail. -/
theorem airyEntrance_directional_growth_of_brownianMelon_earlyCrossing
    {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x')
    (d : ℕ → ℕ) (u τ scale b c : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (hτ : ∀ k, 0 < τ k) (hscale : ∀ k, 0 ≤ scale k)
    (hRatio : Tendsto (fun k ↦ u k/τ k) atTop atTop)
    (hμ : Tendsto (fun k ↦ brownianMelonRescaledLaw (d k) (u k) (τ k) (scale k) (b k) (c k))
      atTop (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure))
    (hLate : ∀ (ε : ℝ≥0∞), 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      (brownianMelonRescaledLaw (d k) (u k) (τ k) (scale k) (b k) (c k)).toMeasure
        (lineEnsembleHasMaximizingCrossingBy 0 n (d k-(n+1)) (x'-u k/τ k)
          (airySheetLastPassageStart x n) 0)ᶜ ≤ ε) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε := by
  let μs (k : ℕ) := brownianMelonRescaledLaw (d k) (u k) (τ k) (scale k) (b k) (c k)
  let s (k : ℕ) := x'-u k/τ k
  let o (k : ℕ) := b k*(x'-s k)-c k
  have hs : Tendsto s atTop atBot := by
    apply tendsto_atBot.mpr
    intro M
    filter_upwards [hRatio.eventually_ge_atTop (x'-M)] with k hk
    unfold s
    linarith only [hk]
  refine airyEntrance_directional_growth_of_melon_marginal_and_earlyCrossing hx hx' μs hμ d s o hd hs ?_ hLate
  intro y
  filter_upwards [hRatio.eventually_ge_atTop (x'-y)] with k hk
  have ht : τ k*x' ≤ u k+τ k*y := by
    have h := (le_div_iff₀ (hτ k)).mp hk
    nlinarith only [h]
  exact map_rescaledBrownianMelon_fullDepth_eq_shiftedTop
    (d k) (u k) (b k) (c k) (hτ k) (hscale k) hx'.le ht

/-- The Brownian melon at dimension `k+1` in the usual Airy edge chart. -/
@[expose] def standardAiryEdgeBrownianMelonLaw (k : ℕ) : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) :=
  let N : ℝ := k+1
  brownianMelonRescaledLaw k N (2*N^(2/3:ℝ)) (N^(-(1/3):ℝ)) (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ))

/-- The normalized source corresponding to a positive raw Brownian
start on the `2 N^(2/3)` scale. -/
@[expose] def standardAiryEdgeBrownianSource (x' : ℝ) (k : ℕ) : ℝ :=
  x'-((k:ℝ)+1)/(2*((k:ℝ)+1)^(2/3:ℝ))

/-- In the actual Airy edge chart, weak path convergence and the right
crossing-clock tail are sufficient for the exact level-zero entrance estimate. -/
theorem airyEntrance_directional_growth_of_standardBrownianMelon
    {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x')
    (hμ : Tendsto standardAiryEdgeBrownianMelonLaw atTop
      (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure))
    (hLate : ∀ (ε : ℝ≥0∞), 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      (standardAiryEdgeBrownianMelonLaw k).toMeasure
        (lineEnsembleHasMaximizingCrossingBy 0 n (k-(n+1)) (standardAiryEdgeBrownianSource x' k)
          (airySheetLastPassageStart x n) 0)ᶜ ≤ ε) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε := by
  let N (k : ℕ) : ℝ := k+1
  let τ (k : ℕ) := 2*(N k)^(2/3:ℝ)
  have hN (k : ℕ) : 0 < N k := by unfold N; positivity
  have hτ (k : ℕ) : 0 < τ k := by unfold τ; positivity [hN k]
  have hScale (k : ℕ) : 0 ≤ (N k)^(-(1/3):ℝ) := Real.rpow_nonneg (hN k).le _
  have hRatioEq (k : ℕ) : N k/τ k = (N k)^(1/3:ℝ)/2 := by
    unfold τ
    have hP : (N k)^(1/3:ℝ)*(N k)^(2/3:ℝ) = N k := by
      rw [← Real.rpow_add (hN k),show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]
    calc
      _ = ((N k)^(1/3:ℝ)*(N k)^(2/3:ℝ))/(2*(N k)^(2/3:ℝ)) := by rw [hP]
      _ = _ := by field_simp [ne_of_gt (Real.rpow_pos_of_pos (hN k) (2/3:ℝ))]
  have hNT : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hRatio : Tendsto (fun k ↦ N k/τ k) atTop atTop := by
    simp_rw [hRatioEq]
    exact ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp hNT).atTop_div_const (by norm_num)
  exact airyEntrance_directional_growth_of_brownianMelon_earlyCrossing hx hx' id N τ
    (fun k ↦ (N k)^(-(1/3):ℝ)) (fun k ↦ -2*(N k)^(1/3:ℝ)) (fun k ↦ -2*(N k)^(2/3:ℝ))
    tendsto_id hτ hScale hRatio hμ hLate

/-- A fixed positive slack in the requested direction absorbs any
sufficiently small characteristic-clock error relative to the square-root depth. -/
theorem exists_airySheetLastPassageStart_sqrt_gap {x x' : ℝ} (hx' : 0 < x') (hxx' : x' < x) :
    ∃ δ > 0, ∀ n, airySheetLastPassageStart x' n+δ*Real.sqrt ((n+1:ℕ):ℝ) ≤ airySheetLastPassageStart x n := by
  have hx : 0 < x := hx'.trans hxx'
  have hRoot : Real.sqrt (2*x') < Real.sqrt (2*x) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hD : 0 < (Real.sqrt (2*x'))⁻¹-(Real.sqrt (2*x))⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (Real.sqrt_pos.mpr (show 0 < 2*x by positivity))
      (Real.sqrt_pos.mpr (show 0 < 2*x' by positivity))).mpr hRoot)
  refine ⟨(Real.sqrt (2*x'))⁻¹-(Real.sqrt (2*x))⁻¹,hD,fun n ↦ ?_⟩
  unfold airySheetLastPassageStart
  rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity)]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact le_of_eq (by ring)

/-- A one-sided characteristic estimate on the rightmost full Brownian
melon clock gives the growing-depth crossing premise in the Airy estimate. -/
theorem airyEntrance_directional_growth_of_standardBrownianMelon_characteristic
    {x x' : ℝ} (hx' : 0 < x') (hxx' : x' < x)
    (hμ : Tendsto standardAiryEdgeBrownianMelonLaw atTop
      (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure))
    (hClock : ∀ (δ : ℝ) (ε : ℝ≥0∞), 0 < δ → 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      ∃ (hsy : standardAiryEdgeBrownianSource x' k ≤ 0),
        (standardAiryEdgeBrownianMelonLaw k).toMeasure
          {f | airySheetLastPassageStart x' n+δ*Real.sqrt ((n+1:ℕ):ℝ) <
            lineEnsembleReverseJumpTimes k (rightmostLineEnsembleGeodesic f 0 k hsy) (n+1)} ≤ ε) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε := by
  refine airyEntrance_directional_growth_of_standardBrownianMelon (hx'.trans hxx') hx' hμ ?_
  intro ε hε
  obtain ⟨δ,hδ,hGap⟩ := exists_airySheetLastPassageStart_sqrt_gap hx' hxx'
  filter_upwards [hClock δ ε hδ hε] with n hn
  filter_upwards [hn,eventually_ge_atTop (n+1)] with k hk hkN
  obtain ⟨hsy,hb⟩ := hk
  have hCut : airySheetLastPassageStart x n ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
  have h := measure_lineEnsembleHasMaximizingCrossingBy_compl_le_rightmost
    (standardAiryEdgeBrownianMelonLaw k).toMeasure 0 n (k-(n+1)) hCut hsy
  have hRank : n+1+(k-(n+1)) = k := Nat.add_sub_of_le hkN
  rw [hRank] at h
  exact h.trans ((measure_mono fun f hf ↦ (hGap n).trans_lt hf).trans hb)

end HalfSpaceKPZ.Polymer
