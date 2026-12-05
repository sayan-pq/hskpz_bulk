module

public import HalfSpaceKPZ.Polymer.AiryRestoredLastPassageOrigin
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Endpoint comparison for the canonical Airy entrance clocks -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The rightmost maximizing jump vector translates with its two
endpoints. The common affine compensation changes only the weight. -/
theorem rightmostLineEnsembleGeodesic_parabolic_translate (a : ℝ) (f : ℕ → C(ℝ,ℝ))
    (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    rightmostLineEnsembleGeodesic f base k (show a+s ≤ a+t by linarith) =
      fun j ↦ a+rightmostLineEnsembleGeodesic (parabolicAiryRankedPathTranslate a f) base k hst j := by
  let g := parabolicAiryRankedPathTranslate a f
  let u := rightmostLineEnsembleGeodesic g base k hst
  let v := rightmostLineEnsembleGeodesic f base k (show a+s ≤ a+t by linarith)
  let w (j : Fin (k+2)) := a+u j
  have hu : IsGreatest (lineEnsembleGeodesicSet g base k s t) u :=
    isGreatest_rightmostLineEnsembleGeodesic g base k hst
  have hv : IsGreatest (lineEnsembleGeodesicSet f base k (a+s) (a+t)) v :=
    isGreatest_rightmostLineEnsembleGeodesic f base k (by linarith)
  have hW (q : Fin (k+2) → ℝ) (hq : q ∈ lineEnsembleJumpTimes k s t) :
      lineEnsemblePathWeight g base k q =
        lineEnsemblePathWeight f base k (fun i ↦ a+q i)+2*a*(t-s) := by
    have h := lineEnsemblePathWeight_parabolic_translate a f base k q
    rw [hq.2.2,hq.2.1] at h
    exact h
  have hL : lineEnsembleLastPassage g base k s t =
      lineEnsembleLastPassage f base k (a+s) (a+t)+2*a*(t-s) :=
    lineEnsembleLastPassage_parabolic_translate a f base k hst
  have hWin : w ∈ lineEnsembleGeodesicSet f base k (a+s) (a+t) := by
    refine ⟨⟨fun _ _ h ↦ by linarith only [hu.1.1.1 h],
      congrArg (a+·) hu.1.1.2.1,congrArg (a+·) hu.1.1.2.2⟩,?_⟩
    have hu' := hu.1.2
    have hWu := hW u hu.1.1
    change lineEnsembleLastPassage g base k s t = lineEnsemblePathWeight g base k u at hu'
    change lineEnsembleLastPassage f base k (a+s) (a+t) = lineEnsemblePathWeight f base k w
    unfold w
    linarith only [hu',hWu,hL]
  change v = w
  apply le_antisymm ?_ (hv.2 hWin)
  let q (i : Fin (k+2)) := v i-a
  have hq : q ∈ lineEnsembleJumpTimes k s t := by
    refine ⟨fun i j hij ↦ by unfold q; linarith only [hv.1.1.1 hij],?_ ,?_⟩
    · unfold q
      rw [hv.1.1.2.1]
      ring
    · unfold q
      rw [hv.1.1.2.2]
      ring
  have hV : (fun i ↦ a+q i) = v := funext fun _ ↦ by unfold q; ring
  have hq' : q ∈ lineEnsembleGeodesicSet g base k s t := by
    refine ⟨hq,?_⟩
    rw [hL,hW q hq,hV,hv.1.2]
  have hQu := hu.2 hq'
  intro i
  have h := hQu i
  change v i-a ≤ u i at h
  change v i ≤ a+u i
  linarith

/-- The translated entrance clock has the translated law, with no
additional fluctuation from the parabolic compensation. -/
theorem map_rightmostLineEnsembleReverseJumpTimes_parabolic_translate
    (a : ℝ) (base n r : ℕ) {s t : ℝ} (hst : s ≤ t) :
    parabolicAiryRankedPathLaw.map (fun f ↦ lineEnsembleReverseJumpTimes n
        (rightmostLineEnsembleGeodesic f base n (show a+s ≤ a+t by linarith)) r) =
      parabolicAiryRankedPathLaw.map (fun f ↦ a+lineEnsembleReverseJumpTimes n
        (rightmostLineEnsembleGeodesic f base n hst) r) := by
  let A (f : ℕ → C(ℝ,ℝ)) := a+lineEnsembleReverseJumpTimes n
    (rightmostLineEnsembleGeodesic f base n hst) r
  let T := parabolicAiryRankedPathTranslate a
  have mA : Measurable A := measurable_const.add
    ((measurable_pi_apply _).comp (measurable_rightmostLineEnsembleGeodesic base n hst))
  have mT : Measurable T := (continuous_parabolicAiryRankedPathTranslate a).measurable
  have hEq : (fun f ↦ lineEnsembleReverseJumpTimes n
      (rightmostLineEnsembleGeodesic f base n (show a+s ≤ a+t by linarith)) r) = A ∘ T := by
    funext f
    rw [rightmostLineEnsembleGeodesic_parabolic_translate a f base n hst]
    rfl
  rw [hEq,← Measure.map_map mA mT,map_parabolicAiryRankedPathLaw_translate]

private theorem rightmostLineEnsembleGeodesic_eq_of_endpoints_eq
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) {s t s' t' : ℝ} (h : s ≤ t) (h' : s' ≤ t')
    (hs : s = s') (ht : t = t') :
    rightmostLineEnsembleGeodesic f base n h = rightmostLineEnsembleGeodesic f base n h' := by
  subst s'
  subst t'
  rfl

/-- At fixed depth and initial time, increasing the terminal by d
moves the entrance law to the right by at most d in stochastic order. -/
theorem measure_rightmost_entrance_endpoint_comparison (base n r : ℕ)
    {s y z : ℝ} (hsy : s ≤ y) (hyz : y ≤ z) (b : ℝ) :
    let M := parabolicAiryRankedPathLaw
    let hsz : s ≤ z := hsy.trans hyz
    let Y (f : ℕ → C(ℝ,ℝ)) := lineEnsembleReverseJumpTimes n
      (rightmostLineEnsembleGeodesic f base n hsy) r
    let Z (f : ℕ → C(ℝ,ℝ)) := lineEnsembleReverseJumpTimes n
      (rightmostLineEnsembleGeodesic f base n hsz) r
    M {f | Z f < b} ≤ M {f | Y f < b} ∧
      M {f | Y f < b} ≤ M {f | Z f < b+(z-y)} := by
  intro M hsz Y Z
  constructor
  · apply measure_mono
    intro f hf
    exact (rightmostLineEnsembleGeodesic_mono_endpoints f base n hsy hsz le_rfl hyz _).trans_lt hf
  let d := z-y
  let s' := s-d
  have h's : s' ≤ s := by unfold s' d; linarith
  have h' : s' ≤ y := h's.trans hsy
  let Y' (f : ℕ → C(ℝ,ℝ)) := lineEnsembleReverseJumpTimes n
    (rightmostLineEnsembleGeodesic f base n h') r
  have hSmaller (f : ℕ → C(ℝ,ℝ)) : Y' f ≤ Y f :=
    rightmostLineEnsembleGeodesic_mono_endpoints f base n h' hsy h's le_rfl _
  have hsEq : d+s' = s := by unfold s' d; ring
  have hyEq : d+y = z := by unfold d; ring
  have hLaw := map_rightmostLineEnsembleReverseJumpTimes_parabolic_translate d base n r h'
  let W (f : ℕ → C(ℝ,ℝ)) := lineEnsembleReverseJumpTimes n
    (rightmostLineEnsembleGeodesic f base n (show d+s' ≤ d+y by linarith)) r
  have hW : W = Z := funext fun f ↦ congrArg (fun q ↦ lineEnsembleReverseJumpTimes n q r)
    (rightmostLineEnsembleGeodesic_eq_of_endpoints_eq f base n (by linarith) hsz hsEq hyEq)
  have hZZ : parabolicAiryRankedPathLaw.map Z =
      parabolicAiryRankedPathLaw.map (fun f ↦ d+Y' f) := by
    change parabolicAiryRankedPathLaw.map W = _ at hLaw
    rwa [hW] at hLaw
  have mZ : Measurable Z := (measurable_pi_apply _).comp (measurable_rightmostLineEnsembleGeodesic base n hsz)
  have mY' : Measurable (fun f ↦ d+Y' f) := measurable_const.add
    ((measurable_pi_apply _).comp (measurable_rightmostLineEnsembleGeodesic base n h'))
  have hMeas := congrArg (fun μ : Measure ℝ ↦ μ (Iio (b+d))) hZZ
  rw [Measure.map_apply mZ measurableSet_Iio,Measure.map_apply mY' measurableSet_Iio] at hMeas
  change M {f | Y f < b} ≤ M (Z ⁻¹' Iio (b+d))
  rw [hMeas]
  apply measure_mono
  intro f hf
  change d+Y' f < b+d
  have h := (hSmaller f).trans_lt hf
  linarith only [h]

/-- To establish eventual lower entrance tightness at every terminal
time, it suffices to establish it at the origin. -/
theorem airyRightmost_entrance_tightness_of_tightness_at_zero {x : ℝ} (hx : 0 < x)
    (hZero : ∀ (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ b : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic x 0 n f) (r+1) < b} ≤ ε) :
    ∀ (y : ℝ) (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ b : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic x y n f) (r+1) < b} ≤ ε := by
  intro y r ε hε
  obtain ⟨b,hb⟩ := hZero r ε hε
  refine ⟨b+min 0 y,?_⟩
  filter_upwards [hb,(tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot (min 0 y)]
    with n hn hs
  have hs0 : airySheetLastPassageStart x n ≤ 0 := hs.trans (min_le_left _ _)
  have hsy : airySheetLastPassageStart x n ≤ y := hs.trans (min_le_right _ _)
  simp only [rightmostAiryFiniteGeodesic,dite_eq_left hs0] at hn
  simp only [rightmostAiryFiniteGeodesic,dite_eq_left hsy]
  by_cases hy : 0 ≤ y
  · rw [min_eq_left hy,add_zero]
    exact ((measure_rightmost_entrance_endpoint_comparison 0 n (r+1) hs0 hy b).1).trans hn
  · have hy' : y ≤ 0 := le_of_not_ge hy
    rw [min_eq_right hy']
    have h := (measure_rightmost_entrance_endpoint_comparison 0 n (r+1) hsy hy' (b+y)).2
    rw [show b+y+(0-y) = b by ring] at h
    exact h.trans hn

/-- Increasing the positive source coordinate moves its canonical
finite starting point to the right at every fixed depth. -/
theorem airySheetLastPassageStart_mono_pos {x x' : ℝ} (hx : 0 < x) (hxx' : x ≤ x') (n : ℕ) :
    airySheetLastPassageStart x n ≤ airySheetLastPassageStart x' n := by
  unfold airySheetLastPassageStart
  apply neg_le_neg
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Eventual lower entrance tightness is monotone in the positive
source coordinate. -/
theorem airyRightmost_entrance_tightness_of_smaller_direction
    {x x' : ℝ} (hx : 0 < x) (hxx' : x ≤ x') (y : ℝ)
    (h : ∀ (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ b : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic x y n f) (r+1) < b} ≤ ε) :
    ∀ (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ b : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic x' y n f) (r+1) < b} ≤ ε := by
  intro r ε hε
  obtain ⟨b,hb⟩ := h r ε hε
  refine ⟨b,?_⟩
  have hx' := hx.trans_le hxx'
  filter_upwards [hb,(tendsto_airySheetLastPassageStart_atBot hx').eventually_le_atBot y] with n hn hY
  have hStart := airySheetLastPassageStart_mono_pos hx hxx' n
  have hY' := hStart.trans hY
  refine (measure_mono ?_).trans hn
  intro f hf
  simp only [rightmostAiryFiniteGeodesic,dite_eq_left hY] at hf
  simp only [rightmostAiryFiniteGeodesic,dite_eq_left hY']
  exact (rightmostLineEnsembleGeodesic_mono_endpoints f 0 n hY' hY hStart le_rfl _).trans_lt hf

/-- To obtain lower entrance tightness for all positive directions and
terminals, it suffices to prove it at terminal zero on a supplied
sequence of positive directions tending to zero. -/
theorem airyRightmost_entrance_tightness_of_directions_tendsto_zero
    (x : ℕ → ℝ) (hx : ∀ j, 0 < x j) (hLimit : Tendsto x atTop (𝓝 0))
    (h : ∀ (j r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ b : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic (x j) 0 n f) (r+1) < b} ≤ ε) :
    ∀ (z : ℝ), 0 < z → ∀ (y : ℝ) (r : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ b : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | lineEnsembleReverseJumpTimes n
        (rightmostAiryFiniteGeodesic z y n f) (r+1) < b} ≤ ε := by
  intro z hz
  obtain ⟨j,hj⟩ := (hLimit.eventually_lt_const hz).exists
  exact airyRightmost_entrance_tightness_of_tightness_at_zero hz
    (airyRightmost_entrance_tightness_of_smaller_direction (hx j) hj.le 0 (h j))

end HalfSpaceKPZ.Polymer
