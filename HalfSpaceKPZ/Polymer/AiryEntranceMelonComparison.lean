module

public import HalfSpaceKPZ.Polymer.AiryEntranceDirectionalGrowth
public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalMelon
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Maps.Proper.Basic

/-! # A one-sided Brownian melon comparison for the Airy entrance estimate -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A maximizing path to `y` can enter the bottom `k+1` lines by the cut `c`. -/
@[expose] def lineEnsembleHasMaximizingCrossingBy (base k l : ℕ) (s c y : ℝ) : Set (ℕ → C(ℝ,ℝ)) :=
  {f | ∃ u ∈ Icc s c, lineEnsembleLastPassage f base (k+1+l) s y =
    lineEnsembleLastPassage f (base+k+1) l s u + lineEnsembleLastPassage f base k u y}

/-- A full path to the larger endpoint that crosses the cut early yields a
lower bound for the increment from the prescribed source on the shallower line. -/
theorem lineEnsembleLastPassage_increment_le_of_maximizingCrossingBy
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s c a y : ℝ} (hsc : s ≤ c) (hca : c ≤ a) (hay : a ≤ y)
    (h : f ∈ lineEnsembleHasMaximizingCrossingBy base k l s c y) :
    lineEnsembleLastPassage f base (k+1+l) s y - lineEnsembleLastPassage f base (k+1+l) s a ≤
      lineEnsembleLastPassage f base k c y - lineEnsembleLastPassage f base k c a := by
  obtain ⟨u,hu,hU⟩ := h
  obtain ⟨v,hv,hV⟩ := (lineEnsembleLastPassage_lineCut f base k l (hsc.trans hca)).1
  have hua : u ≤ a := hu.2.trans hca
  have hFull := (lineEnsembleLastPassage_increment_between_crossings f base k l hv
    ⟨hu.1,hua.trans hay⟩ hay hV hU).2 hua
  have hMono := lineEnsembleLastPassage_add_le_ordered f base k hu.2 hca hay
  linarith only [hFull,hMono]

/-- The full-depth restored endpoint increment before taking the Airy limit. -/
@[expose] def restoredFullDepthIncrement (f : ℕ → C(ℝ,ℝ)) (depth : ℕ) (s a y : ℝ) : ℝ :=
  lineEnsembleLastPassage f 0 depth s y-lineEnsembleLastPassage f 0 depth s a+y^2-a^2

/-- The weak-limit lower tail is bounded by the liminf of the sum of the
full-depth lower tail and the probability of failing to find an early crossing. -/
theorem measure_airyEntranceRestoredIncrement_le_liminf_of_earlyCrossing
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))} {μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto μs atTop (𝓝 μ)) (x : ℝ) (n : ℕ) {a y : ℝ}
    (hca : airySheetLastPassageStart x n ≤ a) (hay : a ≤ y)
    (d : ℕ → ℕ) (s : ℕ → ℝ)
    (hAdmissible : ∀ᶠ k in atTop, n+1 ≤ d k ∧ s k ≤ airySheetLastPassageStart x n)
    (M : ℝ) {η : ℝ} (hη : 0 < η) :
    μ.toMeasure {f | airyEntranceRestoredIncrement f x a y n ≤ M} ≤
      atTop.liminf fun k ↦
        (μs k).toMeasure {f | restoredFullDepthIncrement f (d k) (s k) a y < M+η} +
          (μs k).toMeasure (lineEnsembleHasMaximizingCrossingBy 0 n (d k-(n+1)) (s k)
            (airySheetLastPassageStart x n) y)ᶜ := by
  let E : Set (ℕ → C(ℝ,ℝ)) := {f | airyEntranceRestoredIncrement f x a y n < M+η}
  have hOpen : IsOpen E := isOpen_lt
    (((continuous_airySheetLastPassageIncrement x a y n).add continuous_const).sub continuous_const)
    continuous_const
  apply (measure_mono (t := E) (fun _ hf ↦ lt_of_le_of_lt hf (lt_add_of_pos_right _ hη))).trans
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hOpen).trans
  refine liminf_le_liminf ?_ (hv := ⟨0,Eventually.of_forall fun _ ↦ zero_le⟩)
    (hu := isCoboundedUnder_ge_of_le atTop (x := ⊤) fun _ ↦ le_top)
  filter_upwards [hAdmissible] with k hk
  let C := lineEnsembleHasMaximizingCrossingBy 0 n (d k-(n+1)) (s k) (airySheetLastPassageStart x n) y
  let U : Set (ℕ → C(ℝ,ℝ)) := {f | restoredFullDepthIncrement f (d k) (s k) a y < M+η}
  have hSub : E ⊆ U ∪ Cᶜ := by
    intro f hf
    by_cases hFC : f ∈ C
    · left
      have hInc := lineEnsembleLastPassage_increment_le_of_maximizingCrossingBy f 0 n (d k-(n+1))
        hk.2 hca hay hFC
      rw [Nat.add_sub_of_le hk.1] at hInc
      change airyEntranceRestoredIncrement f x a y n < M+η at hf
      change restoredFullDepthIncrement f (d k) (s k) a y < M+η
      unfold restoredFullDepthIncrement airyEntranceRestoredIncrement airySheetLastPassageIncrement at *
      linarith only [hInc,hf]
    · exact Or.inr hFC
  exact (measure_mono hSub).trans (measure_union_le U Cᶜ)

/-- An upper-tail bound for the position of a full Brownian melon crossing
and a scalar full-depth increment bound imply the Airy entrance estimate. -/
theorem airyEntrance_directional_growth_of_fullDepth_earlyCrossing
    {x : ℝ} (hx : 0 < x) (μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hμ : Tendsto μs atTop (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure)))
    (d : ℕ → ℕ) (s : ℕ → ℝ) (hd : Tendsto d atTop atTop) (hs : Tendsto s atTop atBot)
    (hFull : ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ k in atTop,
      (μs k).toMeasure {f | restoredFullDepthIncrement f (d k) (s k) a 0 < M} ≤ ε)
    (hLate : ∀ (ε : ℝ≥0∞), 0 < ε → ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      (μs k).toMeasure (lineEnsembleHasMaximizingCrossingBy 0 n (d k-(n+1)) (s k)
        (airySheetLastPassageStart x n) 0)ᶜ ≤ ε) :
    ∀ (M : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < 0, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a 0 n ≤ M} ≤ ε := by
  intro M ε hε
  have hHalf := ENNReal.half_pos hε.ne'
  obtain ⟨a,ha,hF⟩ := hFull (M+1) (ε/2) hHalf
  refine ⟨a,ha,?_⟩
  filter_upwards [(tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot a,hLate (ε/2) hHalf]
    with n hn hN
  have hAdm : ∀ᶠ k in atTop, n+1 ≤ d k ∧ s k ≤ airySheetLastPassageStart x n :=
    (hd.eventually_ge_atTop (n+1)).and (hs.eventually_le_atBot (airySheetLastPassageStart x n))
  have hBound := measure_airyEntranceRestoredIncrement_le_liminf_of_earlyCrossing
    hμ x n hn ha.le d s hAdm M zero_lt_one
  refine hBound.trans (liminf_le_of_frequently_le' ?_)
  apply Eventually.frequently
  filter_upwards [hF,hN] with k hkF hkN
  exact (add_le_add hkF hkN).trans_eq (ENNReal.add_halves _)

end HalfSpaceKPZ.Polymer
