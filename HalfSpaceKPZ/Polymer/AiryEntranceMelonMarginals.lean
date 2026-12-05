module

public import HalfSpaceKPZ.Polymer.AiryEntranceMelonComparison
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Scalar rectangle control from the shifted melon top marginal -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Tightness of the prelimit restored top height with one common threshold
for all fixed times. The eventual index is allowed to depend on the time. -/
theorem exists_eventually_measure_restoredTop_abs_tail_le
    {μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto μs atTop (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, ∀ᶠ k in atTop,
      (μs k).toMeasure {f | B ≤ |f 0 y+y^2|} ≤ ε := by
  rcases eq_or_ne ε ∞ with rfl | hεfin
  · exact ⟨0,le_rfl,fun _ ↦ Eventually.of_forall fun _ ↦ le_top⟩
  let μ := parabolicAiryRankedPathLaw
  let G (y : ℝ) (f : ℕ → C(ℝ,ℝ)) := f 0 y+y^2
  have cG (y : ℝ) : Continuous (G y) := ((continuous_apply 0).eval continuous_const).add continuous_const
  let E (B y : ℝ) := {f | B ≤ |G y f|}
  have hClosed (B y : ℝ) : IsClosed (E B y) := isClosed_le continuous_const (cG y).abs
  have hAnti : Antitone (fun n : ℕ ↦ E n 0) := by
    intro a b hab f hf
    change (b:ℝ) ≤ |G 0 f| at hf
    change (a:ℝ) ≤ |G 0 f|
    exact (Nat.cast_le.mpr hab).trans hf
  have hEmpty : (⋂ n : ℕ, E n 0) = ∅ := by
    ext f
    refine ⟨fun hf ↦ ?_,False.elim⟩
    obtain ⟨n,hn⟩ := exists_nat_gt |G 0 f|
    exact hn.not_ge (mem_iInter.mp hf n)
  have hT := tendsto_measure_iInter_atTop (μ := μ) (fun n : ℕ ↦ (hClosed n 0).measurableSet.nullMeasurableSet)
    hAnti ⟨0,measure_ne_top _ _⟩
  rw [hEmpty,measure_empty] at hT
  have hHalf := ENNReal.half_pos hε.ne'
  obtain ⟨n,hn⟩ := (hT.eventually_lt_const hHalf).exists
  refine ⟨n,Nat.cast_nonneg _,fun y ↦ ?_⟩
  let H := {z : ℝ | (n:ℝ) ≤ |z|}
  have mH : MeasurableSet H := (isClosed_le continuous_const continuous_abs).measurableSet
  have hLaw : μ (E n y) = μ (E n 0) := by
    have h := congrArg (fun ν : Measure ℝ ↦ ν H)
      (map_parabolicAiryRankedPathLaw_add_square_eq_at_zero 0 y)
    change μ (G y ⁻¹' H) = μ (G 0 ⁻¹' H)
    rw [← Measure.map_apply (cG y).measurable mH,← Measure.map_apply (cG 0).measurable mH]
    simpa only [G,zero_pow (by decide : 2 ≠ 0),add_zero] using h
  have hL := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (hClosed n y)
  have hLt : atTop.limsup (fun k ↦ (μs k).toMeasure (E n y)) < ε :=
    hL.trans_lt ((hLaw.trans_lt hn).trans (ENNReal.half_lt_self hε.ne' hεfin))
  exact (eventually_lt_of_limsup_lt hLt).mono fun _ hk ↦ hk.le

set_option maxHeartbeats 800000 in
/-- The translated one-point top law supplies the full-depth increment
bound, without a joint distribution formula for the two rectangle endpoints. -/
theorem eventually_measure_fullDepthIncrement_lt_of_shiftedTop
    {μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto μs atTop (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure))
    {x' : ℝ} (hx' : 0 < x') (d : ℕ → ℕ) (s c : ℕ → ℝ)
    (hRect : ∀ y : ℝ, ∀ᶠ k in atTop,
      (μs k).toMeasure.map (fun f ↦ lineEnsembleLastPassage f 0 (d k) (s k) y-c k) =
      (μs k).toMeasure.map (fun f ↦ f 0 (y-x'))) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ k in atTop,
      (μs k).toMeasure {f | restoredFullDepthIncrement f (d k) (s k) a 0 < M} ≤ ε := by
  intro M ε hε
  have hHalf := ENNReal.half_pos hε.ne'
  obtain ⟨B,_,hB⟩ := exists_eventually_measure_restoredTop_abs_tail_le hμ (ε/2) hHalf
  let a := min (-1) (-(M+2*B+1)/(2*x'))
  have ha : a < 0 := (min_le_left _ _).trans_lt (by norm_num)
  have hSlope : M+2*B < -2*a*x' := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*x')).mp (min_le_right (-1) (-(M+2*B+1)/(2*x')))
    nlinarith only [h]
  refine ⟨a,ha,?_⟩
  let X (k : ℕ) (y : ℝ) (f : ℕ → C(ℝ,ℝ)) := lineEnsembleLastPassage f 0 (d k) (s k) y-c k
  let U (k : ℕ) (y : ℝ) := {f | B ≤ |X k y f+(y-x')^2|}
  have cX (k : ℕ) (y : ℝ) : Continuous (X k y) := by
    unfold X
    exact ((continuous_lineEnsembleLastPassage 0 (d k)).comp
      (f := fun f : ℕ → C(ℝ,ℝ) ↦ (f,(s k,y))) (continuous_id.prodMk continuous_const)).sub continuous_const
  have hU (y : ℝ) : ∀ᶠ k in atTop, (μs k).toMeasure (U k y) ≤ ε/2 := by
    filter_upwards [hRect y,hB (y-x')] with k hk hr
    let V := {z : ℝ | B ≤ |z+(y-x')^2|}
    have mV : MeasurableSet V :=
      (isClosed_le continuous_const (continuous_id.add continuous_const).abs).measurableSet
    have mG : Measurable (fun (f : ℕ → C(ℝ,ℝ)) ↦ f 0 (y-x')) :=
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply 0)
    have h := congrArg (fun μ : Measure ℝ ↦ μ V) hk
    rw [Measure.map_apply (cX k y).measurable mV,Measure.map_apply mG mV] at h
    exact h.trans_le hr
  filter_upwards [hU 0,hU a] with k hk₀ hka
  have hSub : {f | restoredFullDepthIncrement f (d k) (s k) a 0 < M} ⊆ U k 0 ∪ U k a := by
    intro f hf
    by_contra h
    have h₀ : -B ≤ X k 0 f+(0-x')^2 := (abs_lt.mp (not_le.mp (fun h₀ : f ∈ U k 0 ↦ h (Or.inl h₀)))).1.le
    have h₁ : X k a f+(a-x')^2 ≤ B := (abs_lt.mp (not_le.mp (fun h₁ : f ∈ U k a ↦ h (Or.inr h₁)))).2.le
    change restoredFullDepthIncrement f (d k) (s k) a 0 < M at hf
    dsimp only [X,restoredFullDepthIncrement] at h₀ h₁ hf
    nlinarith only [h₀,h₁,hf,hSlope]
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add hk₀ hka).trans_eq (ENNReal.add_halves _)))

/-- Once the translated rectangle marginal agrees with the prelimit top
curve, the only further tail input is the right tail of its crossing clock. -/
theorem airyEntrance_directional_growth_of_melon_marginal_and_earlyCrossing
    {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') (μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hμ : Tendsto μs atTop (𝓝 parabolicAiryRankedPathLaw.toProbabilityMeasure))
    (d : ℕ → ℕ) (s c : ℕ → ℝ) (hd : Tendsto d atTop atTop) (hs : Tendsto s atTop atBot)
    (hRect : ∀ y : ℝ, ∀ᶠ k in atTop,
      (μs k).toMeasure.map (fun f ↦ lineEnsembleLastPassage f 0 (d k) (s k) y-c k) =
      (μs k).toMeasure.map (fun f ↦ f 0 (y-x')))
    (hLate : ∀ (ε : ℝ≥0∞), 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      (μs k).toMeasure (lineEnsembleHasMaximizingCrossingBy 0 n (d k-(n+1)) (s k)
        (airySheetLastPassageStart x n) 0)ᶜ ≤ ε) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε :=
  airyEntrance_directional_growth_of_fullDepth_earlyCrossing hx μs hμ d s hd hs
    (eventually_measure_fullDepthIncrement_lt_of_shiftedTop hμ hx' d s c hRect) hLate

end HalfSpaceKPZ.Polymer
