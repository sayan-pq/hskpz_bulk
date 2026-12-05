module

public import HalfSpaceKPZ.Polymer.AiryEntranceTightnessSubsequence
public import HalfSpaceKPZ.Polymer.AiryRankedPathStrictness
public import HalfSpaceKPZ.Polymer.AiryRankedSpatialStationarity
public import HalfSpaceKPZ.Polymer.LineEnsembleGeodesicSplice
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Early rank entrances force small directional last-passage increments -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- On pointwise ordered lines, the weight of a maximizing path is at
most the final-line height minus the initial-line height. -/
theorem lineEnsembleLastPassage_le_endpoint_difference_of_rank_order
    (f : ℕ → C(ℝ,ℝ)) (hRank : ∀ a, Antitone (fun i ↦ f i a))
    (base k : ℕ) {s y : ℝ} (hsy : s ≤ y) :
    lineEnsembleLastPassage f base k s y ≤ f base y-f (base+k) s := by
  induction k generalizing s with
  | zero => rw [lineEnsembleLastPassage_zero f base hsy,Nat.add_zero]
  | succ k ih =>
    obtain ⟨⟨a,ha,hVal⟩,_⟩ := lineEnsembleLastPassage_lineCut f base k 0 hsy
    rw [Nat.add_zero] at hVal
    rw [hVal,lineEnsembleLastPassage_zero f (base+(k+1)) ha.1]
    have hGap : f (base+(k+1)) a ≤ f (base+k) a :=
      hRank a (Nat.le_succ _)
    linarith only [ih ha.2,hGap]

private theorem exists_occupied_rank_le_of_early_reverse_clock {n r : ℕ} (hr : r ≤ n)
    {q : Fin (n+2) → ℝ} (hq : Monotone q) {a : ℝ}
    (hEarly : lineEnsembleReverseJumpTimes n q (r+1) < a)
    (hEnd : a ≤ q (Fin.last (n+1))) :
    ∃ (b d : ℕ) (hbd : b+d = n), b ≤ r ∧
      q ⟨d,by omega⟩ ≤ a ∧ a ≤ q ⟨d+1,by omega⟩ := by
  classical
  let P (j : ℕ) : Prop := ∃ hj : j < n+2, a ≤ q ⟨j,hj⟩
  have hP : ∃ j, P j := ⟨n+1,by omega,hEnd⟩
  let j := Nat.find hP
  obtain ⟨hj,hAt⟩ := Nat.find_spec hP
  have hBefore (k : ℕ) (hk : k < j) : ¬P k := Nat.find_min hP hk
  have hEq : n+1-(r+1) = n-r := by omega
  have hqClock : q ⟨n-r,by omega⟩ < a := by
    have hIndex : (⟨n-r,by omega⟩ : Fin (n+2)) = ⟨n+1-(r+1),by omega⟩ :=
      Fin.ext hEq.symm
    rw [hIndex]
    exact hEarly
  have hJ : n-r < j := by
    by_contra! h
    exact hqClock.not_ge (hAt.trans (hq (show (⟨j,hj⟩ : Fin (n+2)) ≤ ⟨n-r,by omega⟩ from h)))
  let b := n+1-j
  let d := j-1
  have hbd : b+d = n := by unfold b d; omega
  have hb : b ≤ r := by unfold b; omega
  have hD : d < j := by unfold d; omega
  refine ⟨b,d,hbd,hb,?_,?_⟩
  · by_contra! h
    exact hBefore d hD ⟨by omega,h.le⟩
  · have hD' : d+1 = j := by unfold d; omega
    have hNext : (⟨d+1, hD' ▸ hj⟩ : Fin (n+2)) = ⟨j,hj⟩ := Fin.ext hD'
    rwa [hNext]

/-- If an optimizer enters rank r before the cut at a, its subsequent
increment is bounded by the height difference of just ranks zero and r. -/
theorem lineEnsembleLastPassage_increment_le_of_early_rank_entrance
    (f : ℕ → C(ℝ,ℝ)) (hRank : ∀ a, Antitone (fun i ↦ f i a))
    {n r : ℕ} (hr : r ≤ n) {s a y : ℝ} (hay : a ≤ y)
    {q : Fin (n+2) → ℝ} (hq : q ∈ lineEnsembleJumpTimes n s y)
    (hMax : lineEnsembleLastPassage f 0 n s y = lineEnsemblePathWeight f 0 n q)
    (hEarly : lineEnsembleReverseJumpTimes n q (r+1) < a) :
    lineEnsembleLastPassage f 0 n s y-lineEnsembleLastPassage f 0 n s a ≤ f 0 y-f r a := by
  obtain ⟨b,d,hbd,hb,hEnter,hExit⟩ := exists_occupied_rank_le_of_early_reverse_clock hr hq.1 hEarly
    (hq.2.2 ▸ hay)
  have hsd : q 0 ≤ q ⟨d,by omega⟩ := hq.1 (Fin.zero_le _)
  have hsa : s ≤ a := hq.2.1 ▸ hsd.trans hEnter
  have hY := lineEnsembleLastPassage_eq_of_geodesic_occupied_point_at_depth f 0 b d n hbd hq hMax hEnter hExit
  have hA := lineEnsembleLastPassage_through_point_le f 0 b d hsa (show a ≤ a from le_rfl)
  have hAA : lineEnsembleLastPassage f 0 b a a = 0 := by
    obtain ⟨u,hu,hU,_⟩ := exists_lineEnsembleLastPassage_maximizer f 0 b (show a ≤ a from le_rfl)
    have hConst (i : Fin (b+2)) : u i = a :=
      le_antisymm (hu.2.2 ▸ hu.1 (Fin.le_last i)) (hu.2.1 ▸ hu.1 (Fin.zero_le i))
    simp only [hU,lineEnsemblePathWeight,hConst,sub_self,Finset.sum_const_zero]
  rw [hAA,add_zero,hbd] at hA
  have hTop := lineEnsembleLastPassage_le_endpoint_difference_of_rank_order f hRank 0 b hay
  rw [Nat.zero_add] at hTop
  have hLower := hRank a hb
  linarith only [hY,hA,hTop,hLower]

/-- The rank height with its parabola restored has a stationary
one-point law. -/
theorem map_parabolicAiryRankedPathLaw_add_square_eq_at_zero (r : ℕ) (a : ℝ) :
    parabolicAiryRankedPathLaw.map (fun f ↦ f r a+a^2) =
      parabolicAiryRankedPathLaw.map (fun f ↦ f r 0) := by
  let V := parabolicAiryRankedPathTranslate a
  let E (f : ℕ → C(ℝ,ℝ)) := f r 0
  have mE : Measurable E := (ContinuousMap.measurable_eval 0).comp (measurable_pi_apply r)
  have mV : Measurable V := (continuous_parabolicAiryRankedPathTranslate a).measurable
  have hE : E ∘ V = (fun f ↦ f r a+a^2) := by
    funext f
    change parabolicAiryRankedPathTranslate a f r 0 = f r a+a^2
    rw [parabolicAiryRankedPathTranslate_apply]
    simp
  rw [← hE,← Measure.map_map mE mV,map_parabolicAiryRankedPathLaw_translate]

private theorem exists_stationary_airyrank_abs_tail_le (r : ℕ)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : ℝ, parabolicAiryRankedPathLaw {f | B < |f r a+a^2|} ≤ ε := by
  let μ := parabolicAiryRankedPathLaw.map (fun f ↦ f r 0)
  let V (n : ℕ) : Set ℝ := {s | (n:ℝ) < |s|}
  have mV (n : ℕ) : MeasurableSet (V n) :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hV : Antitone V := by
    intro i j hij s hs
    change (j:ℝ) < |s| at hs
    change (i:ℝ) < |s|
    exact lt_of_le_of_lt (by exact_mod_cast hij) hs
  have hEmpty : (⋂ n, V n) = ∅ := by
    ext s
    refine ⟨fun h ↦ ?_,False.elim⟩
    obtain ⟨N,hN⟩ := exists_nat_ge |s|
    exact (not_lt_of_ge hN) (mem_iInter.mp h N)
  have h0 : (⨅ n, μ (V n)) < ε := by
    rw [← hV.measure_iInter (fun n ↦ (mV n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩,
      hEmpty,measure_empty]
    exact hε
  obtain ⟨N,hN⟩ := iInf_lt_iff.mp h0
  refine ⟨N,fun a ↦ ?_⟩
  have mE : Measurable (fun (f : ℕ → C(ℝ,ℝ)) ↦ f r a+a^2) :=
    ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply r)).add_const _
  have hEq := congrArg (fun m : Measure ℝ ↦ m (V N)) (map_parabolicAiryRankedPathLaw_add_square_eq_at_zero r a)
  rw [Measure.map_apply mE (mV N)] at hEq
  exact hEq.trans_le hN.le

/-- The increment restored to stationary line coordinates. A positive
direction contributes growth as the left test endpoint goes to minus infinity. -/
@[expose] def airyEntranceRestoredIncrement (f : ℕ → C(ℝ,ℝ)) (x a y : ℝ) (n : ℕ) : ℝ :=
  airySheetLastPassageIncrement f x a y n+y^2-a^2

/-- Early entrance implies a small restored increment, unless one of
two one-point Airy ranks has a large absolute height. -/
theorem measure_airyRightmost_entrance_below_le_of_increment
    (x a y B : ℝ) (hay : a ≤ y) (n r : ℕ) (hr : r ≤ n)
    (hs : airySheetLastPassageStart x n ≤ y) :
    parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f) (r+1) < a}
      ≤ parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a y n ≤ 2*B}
        + (parabolicAiryRankedPathLaw {f | B < |f 0 y+y^2|}
          + parabolicAiryRankedPathLaw {f | B < |f r a+a^2|}) := by
  let μ := parabolicAiryRankedPathLaw
  let E : Set (ℕ → C(ℝ,ℝ)) :=
    {f | lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f) (r+1) < a}
  let D : Set (ℕ → C(ℝ,ℝ)) := {f | airyEntranceRestoredIncrement f x a y n ≤ 2*B}
  let U : Set (ℕ → C(ℝ,ℝ)) := {f | B < |f 0 y+y^2|}
  let V : Set (ℕ → C(ℝ,ℝ)) := {f | B < |f r a+a^2|}
  have hSub : E ≤ᵐ[μ] D ∪ (U ∪ V) := by
    filter_upwards [ae_parabolicAiryRankedPathLaw_strict_order] with f hf hE
    by_cases hU : f ∈ U
    · exact Or.inr (Or.inl hU)
    by_cases hV : f ∈ V
    · exact Or.inr (Or.inr hV)
    left
    have hY : f 0 y+y^2 ≤ B := (le_abs_self _).trans (le_of_not_gt hU)
    have hA : -B ≤ f r a+a^2 := (abs_le.mp (le_of_not_gt hV)).1
    obtain ⟨hP,hMax⟩ := (isGreatest_rightmostAiryFiniteGeodesic x y n f hs).1
    have hBound := lineEnsembleLastPassage_increment_le_of_early_rank_entrance
      f (fun t ↦ (hf t).antitone) hr hay hP hMax hE
    change airyEntranceRestoredIncrement f x a y n ≤ 2*B
    dsimp only [airyEntranceRestoredIncrement,airySheetLastPassageIncrement]
    linarith only [hBound,hY,hA]
  have hUV := measure_union_le (μ := μ) U V
  exact (measure_mono_ae hSub).trans ((measure_union_le D (U ∪ V)).trans (add_le_add le_rfl hUV))

/-- A lower growth bound in probability for the restored directional
increment implies fixed-rank lower entrance tightness. -/
theorem airyRightmost_entrance_tightness_of_directional_growth
    {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hGrowth : ∀ (L : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < y, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a y n ≤ L} ≤ ε) :
    ∀ (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ a : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic x y n f) (r+1) < a} ≤ ε := by
  intro r ε hε
  have hHalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  have hQuarter : 0 < ε/2/2 := ENNReal.half_pos hHalf.ne'
  obtain ⟨B,hB⟩ := exists_stationary_airyrank_abs_tail_le 0 (ε/2/2) hQuarter
  obtain ⟨C,hC⟩ := exists_stationary_airyrank_abs_tail_le r (ε/2/2) hQuarter
  obtain ⟨a,hay,hA⟩ := hGrowth (2*max B C) (ε/2) hHalf
  refine ⟨a,?_⟩
  filter_upwards [eventually_ge_atTop r,(tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot y,hA]
    with n hr hs hN
  refine (measure_airyRightmost_entrance_below_le_of_increment x a y (max B C) hay.le n r hr hs).trans ?_
  have hTop : parabolicAiryRankedPathLaw {f | max B C < |f 0 y+y^2|} ≤ ε/2/2 :=
    (measure_mono (fun f hf ↦ lt_of_le_of_lt (le_max_left B C) hf)).trans (hB y)
  have hLow : parabolicAiryRankedPathLaw {f | max B C < |f r a+a^2|} ≤ ε/2/2 :=
    (measure_mono (fun f hf ↦ lt_of_le_of_lt (le_max_right B C) hf)).trans (hC a)
  calc
    _ ≤ ε/2+(ε/2/2+ε/2/2) := add_le_add hN (add_le_add hTop hLow)
    _ = ε := by rw [ENNReal.add_halves,ENNReal.add_halves]

/-- The directional one-point height with the terminal parabola removed.
Its starting point stays at the canonical depth-dependent position. -/
@[expose] def airyEntranceRestoredHeight (f : ℕ → C(ℝ,ℝ)) (x t : ℝ) (n : ℕ) : ℝ :=
  lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) t+t^2

/-- It suffices to have a common deterministic depth centering and a
positive directional tilt. Only the terminal lower tail and uniform left
upper tails of the centered one-point laws enter the comparison. -/
theorem airyEntrance_directional_growth_of_onePoint_bounds
    (x y : ℝ) {slope : ℝ} (hSlope : 0 < slope) (c : ℕ → ℝ)
    (hTerminal : ∀ (ε : ℝ≥0∞), 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredHeight f x y n < c n+slope*y-K} ≤ ε)
    (hLeft : ∀ (ε : ℝ≥0∞), 0 < ε → ∃ K : ℝ, ∀ a < y, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | c n+slope*a+K < airyEntranceRestoredHeight f x a n} ≤ ε) :
    ∀ (L : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < y, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a y n ≤ L} ≤ ε := by
  intro L ε hε
  have hHalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨B,hB⟩ := hTerminal (ε/2) hHalf
  obtain ⟨C,hC⟩ := hLeft (ε/2) hHalf
  let a := min (y-1) (y-(L+B+C+1)/slope)
  have hay : a < y := (min_le_left _ _).trans_lt (by linarith)
  have hDiff : L+B+C < slope*(y-a) := by
    have hA : a ≤ y-(L+B+C+1)/slope := min_le_right _ _
    have hMul := (div_le_iff₀ hSlope).mp (show (L+B+C+1)/slope ≤ y-a by linarith)
    linarith only [hMul]
  refine ⟨a,hay,?_⟩
  filter_upwards [hB,hC a hay] with n hY hA
  let T : Set (ℕ → C(ℝ,ℝ)) :=
    {f | airyEntranceRestoredHeight f x y n < c n+slope*y-B}
  let U : Set (ℕ → C(ℝ,ℝ)) :=
    {f | c n+slope*a+C < airyEntranceRestoredHeight f x a n}
  have hSub : {f | airyEntranceRestoredIncrement f x a y n ≤ L} ⊆ T ∪ U := by
    intro f hD
    by_contra hOut
    have hy : c n+slope*y-B ≤ airyEntranceRestoredHeight f x y n :=
      le_of_not_gt (fun h ↦ hOut (Or.inl h))
    have ha : airyEntranceRestoredHeight f x a n ≤ c n+slope*a+C :=
      le_of_not_gt (fun h ↦ hOut (Or.inr h))
    change airyEntranceRestoredIncrement f x a y n ≤ L at hD
    dsimp only [airyEntranceRestoredIncrement,airySheetLastPassageIncrement] at hD
    dsimp only [airyEntranceRestoredHeight] at hy ha
    linarith only [hy,ha,hD,hDiff,mul_sub slope y a]
  calc
    _ ≤ parabolicAiryRankedPathLaw (T ∪ U) := measure_mono hSub
    _ ≤ parabolicAiryRankedPathLaw T+parabolicAiryRankedPathLaw U := measure_union_le _ _
    _ ≤ ε/2+ε/2 := add_le_add hY hA
    _ = ε := ENNReal.add_halves _

/-- Under the one-sided directional centering estimates there exists
almost surely a subsequential infinite optimizer in the canonical Airy
ensemble. -/
theorem ae_exists_infiniteAiryGeodesic_of_directional_onePoint_bounds
    {x : ℝ} (hx : 0 < x) (y : ℝ) {slope : ℝ} (hSlope : 0 < slope) (c : ℕ → ℝ)
    (hTerminal : ∀ (ε : ℝ≥0∞), 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredHeight f x y n < c n+slope*y-K} ≤ ε)
    (hLeft : ∀ (ε : ℝ≥0∞), 0 < ε → ∃ K : ℝ, ∀ a < y, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | c n+slope*a+K < airyEntranceRestoredHeight f x a n} ≤ ε) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ,
      Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (φ n)
        (rightmostAiryFiniteGeodesic x y (φ n) f)) atTop (𝓝 c) ∧
      IsInfiniteLineEnsembleGeodesic f 0 y c :=
  ae_exists_infiniteAiryGeodesic_of_eventual_entrance_tightness hx y
    (airyRightmost_entrance_tightness_of_directional_growth hx y
      (airyEntrance_directional_growth_of_onePoint_bounds x y hSlope c hTerminal hLeft))

end HalfSpaceKPZ.Polymer
