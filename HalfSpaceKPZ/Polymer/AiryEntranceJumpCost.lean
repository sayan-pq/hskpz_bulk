module

public import HalfSpaceKPZ.Polymer.AiryRestoredLastPassageOrigin
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The jump-cost normalization of directional Airy last passage -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem lineEnsembleLastPassage_self (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (s : ℝ) :
    lineEnsembleLastPassage f base n s s = 0 := by
  obtain ⟨q,hq,hVal,_⟩ := exists_lineEnsembleLastPassage_maximizer f base n (le_rfl : s ≤ s)
  have h (i : Fin (n+2)) : q i = s :=
    le_antisymm (hq.2.2 ▸ hq.1 (Fin.le_last i)) (hq.2.1 ▸ hq.1 (Fin.zero_le i))
  simp only [hVal,lineEnsemblePathWeight,h,sub_self,Finset.sum_const_zero]

/-- Making all jumps at the initial time is feasible and gives the
horizontal increment of the terminal line. -/
theorem lineEnsembleLastPassage_ge_top_increment (f : ℕ → C(ℝ,ℝ)) (base n : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    f base t-f base s ≤ lineEnsembleLastPassage f base n s t := by
  have h := lineEnsembleLastPassage_through_point_le f base 0 n (le_rfl : s ≤ s) hst
  simpa only [Nat.zero_add,Nat.add_zero,lineEnsembleLastPassage_self,
    lineEnsembleLastPassage_zero f base hst,zero_add] using h

private theorem exists_stationary_airy_top_abs_tail_le (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : ℝ, parabolicAiryRankedPathLaw {f | B < |f 0 a+a^2|} ≤ ε := by
  let μ := parabolicAiryRankedPathLaw.map (fun f ↦ f 0 0)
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
  have mE : Measurable (fun (f : ℕ → C(ℝ,ℝ)) ↦ f 0 a+a^2) :=
    ((ContinuousMap.measurable_eval a).comp (measurable_pi_apply (0:ℕ))).add_const _
  have hEq := congrArg (fun m : Measure ℝ ↦ m (V N)) (map_parabolicAiryRankedPathLaw_add_square_eq_at_zero 0 a)
  rw [Measure.map_apply mE (mV N)] at hEq
  exact hEq.trans_le hN.le

private theorem tendsto_airyCanonicalStartLength_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (airyCanonicalStartLength x) atTop atTop :=
  tendsto_neg_atBot_atTop.comp (tendsto_airySheetLastPassageStart_atBot hx)

private theorem eventually_airyCanonicalLength_ratio_gt {x : ℝ} (hx : 0 < x) (a C : ℝ) :
    ∀ᶠ n in atTop, 0 < airyCanonicalStartLength x n+a ∧
      C < ((n+1:ℕ):ℝ)/(airyCanonicalStartLength x n+a) := by
  let L := airyCanonicalStartLength x
  have hLong : Tendsto L atTop atTop := tendsto_airyCanonicalStartLength_atTop hx
  filter_upwards [hLong.eventually_gt_atTop (max |a| (C/x))] with n hn
  have hLA : |a| < L n := lt_of_le_of_lt (le_max_left _ _) hn
  have hC : C/x < L n := lt_of_le_of_lt (le_max_right _ _) hn
  have hL : 0 < L n := (abs_nonneg a).trans_lt hLA
  have hD : 0 < L n+a := by linarith only [hLA,neg_le_abs a]
  have hTop : L n+a ≤ 2*L n := by linarith only [hLA,le_abs_self a]
  have hSq : 2*x*(L n)^2 = ((n+1:ℕ):ℝ) := by
    unfold L airyCanonicalStartLength airySheetLastPassageStart
    rw [neg_neg,Real.sq_sqrt (div_nonneg (by positivity) (by positivity)),← mul_div_assoc,
      mul_comm (2*x),mul_div_cancel_right₀ _ (by positivity : 2*x ≠ 0)]
  refine ⟨hD,((div_lt_iff₀ hx).mp hC).trans_le ?_⟩
  apply (le_div_iff₀ hD).mpr
  calc
    L n*x*(L n+a) ≤ L n*x*(2*L n) := mul_le_mul_of_nonneg_left hTop (mul_nonneg hL.le hx.le)
    _ = ((n+1:ℕ):ℝ) := by rw [← hSq]; ring

/-- With increment path weights, the origin cost before adding the
starting rank height diverges to positive infinity in probability. -/
theorem eventually_measure_airyRestoredOriginCost_le {x : ℝ} (hx : 0 < x) (a K : ℝ)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ n in atTop, parabolicAiryRankedPathLaw
      {f | airyRestoredOriginCost f (airyCanonicalStartLength x n+a) n ≤ K} ≤ ε := by
  let μ := parabolicAiryRankedPathLaw
  have hHalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨B,hB⟩ := exists_stationary_airy_top_abs_tail_le (ε/2) hHalf
  filter_upwards [eventually_airyCanonicalLength_ratio_gt hx a (K+2*B)] with n hN
  let L := airyCanonicalStartLength x n+a
  have hL : 0 < L := hN.1
  let U : Set (ℕ → C(ℝ,ℝ)) := {f | B < |f 0 0|}
  let V : Set (ℕ → C(ℝ,ℝ)) := {f | B < |f 0 (-L)+(-L)^2|}
  have hSub : {f | airyRestoredOriginCost f L n ≤ K} ⊆ U ∪ V := by
    intro f hf
    by_contra h
    have h₀ : -B ≤ f 0 0 := (abs_le.mp (le_of_not_gt (fun hu : f ∈ U ↦ h (Or.inl hu)))).1
    have h₁ : f 0 (-L)+(-L)^2 ≤ B :=
      (abs_le.mp (le_of_not_gt (fun hv : f ∈ V ↦ h (Or.inr hv)))).2
    have hP := lineEnsembleLastPassage_ge_top_increment f 0 n
      (show -L ≤ 0 by linarith)
    change lineEnsembleLastPassage f 0 n (-L) 0-L^2+((n+1:ℕ):ℝ)/L ≤ K at hf
    rw [neg_sq] at h₁
    have hRatio : K+2*B < ((n+1:ℕ):ℝ)/L := hN.2
    linarith only [hP,h₀,h₁,hf,hRatio]
  have hU : μ U ≤ ε/2 := by simpa only [U,zero_pow (by decide : 2 ≠ 0),add_zero] using hB 0
  exact (measure_mono hSub).trans ((measure_union_le U V).trans
    ((add_le_add hU (hB (-L))).trans_eq (ENNReal.add_halves _)))

/-- The unadjusted origin costs cannot satisfy a uniform order-one
tightness statement, even at the unshifted canonical length. -/
theorem not_airyRestoredOriginCost_tightness {x : ℝ} (hx : 0 < x) :
    ¬ (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, ∀ a : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | K < |airyRestoredOriginCost f (airyCanonicalStartLength x n+a) n|} ≤ ε) := by
  intro h
  let μ := parabolicAiryRankedPathLaw
  let η : ℝ≥0∞ := 1/2/2
  have hη : 0 < η := ENNReal.half_pos (ENNReal.half_pos one_ne_zero).ne'
  obtain ⟨K,hK⟩ := h η hη
  obtain ⟨n,hN,hQ⟩ := ((eventually_measure_airyRestoredOriginCost_le hx 0 K η hη).and (hK 0)).exists
  let G (f : ℕ → C(ℝ,ℝ)) := airyRestoredOriginCost f (airyCanonicalStartLength x n+0) n
  let U : Set (ℕ → C(ℝ,ℝ)) := {f | G f ≤ K}
  let V : Set (ℕ → C(ℝ,ℝ)) := {f | K < |G f|}
  have hUnion : U ∪ V = univ := by
    refine eq_univ_of_forall fun f ↦ ?_
    rcases le_or_gt (G f) K with hf | hf
    · exact Or.inl hf
    · exact Or.inr (hf.trans_le (le_abs_self _))
  have hOne : (1:ℝ≥0∞) ≤ η+η := by
    calc
      _ = μ (U ∪ V) := by rw [hUnion,measure_univ]
      _ ≤ μ U+μ V := measure_union_le _ _
      _ ≤ _ := add_le_add hN hQ
  change (1:ℝ≥0∞) ≤ 1/2/2+1/2/2 at hOne
  rw [ENNReal.add_halves] at hOne
  exact (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).not_ge hOne

/-- The loss relative to the endpoint height difference. For ordered
curves it equals the minimum total gap paid at vertical jumps. -/
@[expose] def lineEnsembleLastPassageJumpCost (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (s t : ℝ) : ℝ :=
  f base t-f (base+n) s-lineEnsembleLastPassage f base n s t

theorem lineEnsembleLastPassageJumpCost_nonnegative (f : ℕ → C(ℝ,ℝ))
    (hRank : ∀ a, Antitone (fun i ↦ f i a)) (base n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ lineEnsembleLastPassageJumpCost f base n s t :=
  sub_nonneg.mpr (lineEnsembleLastPassage_le_endpoint_difference_of_rank_order f hRank base n hst)

theorem lineEnsembleLastPassageJumpCost_antitone_terminal (f : ℕ → C(ℝ,ℝ)) (base n : ℕ)
    {s a y : ℝ} (hsa : s ≤ a) (hay : a ≤ y) :
    lineEnsembleLastPassageJumpCost f base n s y ≤ lineEnsembleLastPassageJumpCost f base n s a := by
  have h := lineEnsembleLastPassage_through_point_le f base 0 n hsa hay
  simp only [Nat.zero_add,Nat.add_zero,lineEnsembleLastPassage_zero f base hay] at h
  unfold lineEnsembleLastPassageJumpCost
  linarith only [h]

/-- The restored directional increment consists exactly of the terminal
top-line fluctuation and the decrease of the minimal jump cost. -/
theorem airyEntranceRestoredIncrement_eq_jumpCost_drop (f : ℕ → C(ℝ,ℝ))
    (x a y : ℝ) (n : ℕ) :
    airyEntranceRestoredIncrement f x a y n =
      (f 0 y+y^2)-(f 0 a+a^2) +
        (lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) a -
          lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) y) := by
  unfold airyEntranceRestoredIncrement airySheetLastPassageIncrement lineEnsembleLastPassageJumpCost
  ring

/-- Early entrance forces a small jump-cost drop unless the gap from
the top line to the specified rank is large at the cut. -/
theorem measure_airyRightmost_entrance_below_le_of_jumpCost
    (x a y B : ℝ) (hay : a ≤ y) (n r : ℕ) (hr : r ≤ n)
    (hs : airySheetLastPassageStart x n ≤ y) :
    parabolicAiryRankedPathLaw
        {f | lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f) (r+1) < a}
      ≤ parabolicAiryRankedPathLaw {f | lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) a -
          lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) y ≤ B}
        + parabolicAiryRankedPathLaw {f | B < f 0 a-f r a} := by
  let μ := parabolicAiryRankedPathLaw
  let s := airySheetLastPassageStart x n
  let E : Set (ℕ → C(ℝ,ℝ)) :=
    {f | lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f) (r+1) < a}
  let D : Set (ℕ → C(ℝ,ℝ)) :=
    {f | lineEnsembleLastPassageJumpCost f 0 n s a - lineEnsembleLastPassageJumpCost f 0 n s y ≤ B}
  let V : Set (ℕ → C(ℝ,ℝ)) := {f | B < f 0 a-f r a}
  have hSub : E ≤ᵐ[μ] D ∪ V := by
    filter_upwards [ae_parabolicAiryRankedPathLaw_strict_order] with f hRank hE
    by_cases hV : f ∈ V
    · exact Or.inr hV
    left
    have hA : f 0 a-f r a ≤ B := le_of_not_gt hV
    obtain ⟨hP,hMax⟩ := (isGreatest_rightmostAiryFiniteGeodesic x y n f hs).1
    have hBound := lineEnsembleLastPassage_increment_le_of_early_rank_entrance
      f (fun t ↦ (hRank t).antitone) hr hay hP hMax hE
    change lineEnsembleLastPassageJumpCost f 0 n s a-lineEnsembleLastPassageJumpCost f 0 n s y ≤ B
    unfold lineEnsembleLastPassageJumpCost
    linarith only [hA,hBound]
  exact (measure_mono_ae hSub).trans (measure_union_le D V)

/-- The actual restored directional increments have uniformly tight
negative tails for all feasible ordered endpoints. -/
theorem airyEntranceRestoredIncrement_uniform_lower_tail (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (x a y : ℝ) (n : ℕ), airySheetLastPassageStart x n ≤ a → a ≤ y →
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a y n < -K} ≤ ε := by
  let μ := parabolicAiryRankedPathLaw
  obtain ⟨B,hB⟩ := exists_stationary_airy_top_abs_tail_le (ε/2) (ENNReal.half_pos hε.ne')
  refine ⟨2*B,fun x a y n hsa hay ↦ ?_⟩
  let U : Set (ℕ → C(ℝ,ℝ)) := {f | B < |f 0 a+a^2|}
  let V : Set (ℕ → C(ℝ,ℝ)) := {f | B < |f 0 y+y^2|}
  have hSub : {f | airyEntranceRestoredIncrement f x a y n < -(2*B)} ⊆ U ∪ V := by
    intro f hf
    by_contra h
    have hA : f 0 a+a^2 ≤ B := (abs_le.mp (le_of_not_gt (fun hu : f ∈ U ↦ h (Or.inl hu)))).2
    have hY : -B ≤ f 0 y+y^2 := (abs_le.mp (le_of_not_gt (fun hv : f ∈ V ↦ h (Or.inr hv)))).1
    have hD := lineEnsembleLastPassageJumpCost_antitone_terminal f 0 n hsa hay
    change airyEntranceRestoredIncrement f x a y n < -(2*B) at hf
    rw [airyEntranceRestoredIncrement_eq_jumpCost_drop] at hf
    linarith only [hf,hA,hY,hD]
  exact (measure_mono hSub).trans ((measure_union_le U V).trans
    ((add_le_add (hB a) (hB y)).trans_eq (ENNReal.add_halves _)))

/-- The actual nested increment grows in probability exactly when the
minimal jump-cost drop does. Restoring the parabola contributes only
two tight top-line values, uniformly in the moving left terminal. -/
theorem airyEntrance_directional_growth_iff_jumpCost {x : ℝ} (y : ℝ) :
    (∀ (L : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < y, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a y n ≤ L} ≤ ε) ↔
    (∀ (L : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < y, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw
        {f | lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) a -
          lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) y ≤ L} ≤ ε) := by
  let μ := parabolicAiryRankedPathLaw
  let A (a : ℝ) (n : ℕ) (f : ℕ → C(ℝ,ℝ)) := airyEntranceRestoredIncrement f x a y n
  let D (a : ℝ) (n : ℕ) (f : ℕ → C(ℝ,ℝ)) :=
    lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) a -
      lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) y
  change (∀ L ε, 0 < ε → ∃ a < y, ∀ᶠ n in atTop, μ {f | A a n f ≤ L} ≤ ε) ↔
    (∀ L ε, 0 < ε → ∃ a < y, ∀ᶠ n in atTop, μ {f | D a n f ≤ L} ≤ ε)
  have hCompare (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ B : ℝ, ∀ a n L,
        μ {f | A a n f ≤ L} ≤ μ {f | D a n f ≤ L+2*B}+ε ∧
        μ {f | D a n f ≤ L} ≤ μ {f | A a n f ≤ L+2*B}+ε := by
    obtain ⟨B,hB⟩ := exists_stationary_airy_top_abs_tail_le (ε/2) (ENNReal.half_pos hε.ne')
    refine ⟨B,fun a n L ↦ ?_⟩
    let U : Set (ℕ → C(ℝ,ℝ)) := {f | B < |f 0 y+y^2|}
    let V : Set (ℕ → C(ℝ,ℝ)) := {f | B < |f 0 a+a^2|}
    have hUV : μ (U ∪ V) ≤ ε :=
      (measure_union_le U V).trans ((add_le_add (hB y) (hB a)).trans_eq (ENNReal.add_halves _))
    have hClose (f : ℕ → C(ℝ,ℝ)) (hf : f ∉ U ∪ V) : |A a n f-D a n f| ≤ 2*B := by
      change |airyEntranceRestoredIncrement f x a y n-D a n f| ≤ _
      rw [airyEntranceRestoredIncrement_eq_jumpCost_drop,show
        (f 0 y+y^2)-(f 0 a+a^2)+D a n f-D a n f = (f 0 y+y^2)-(f 0 a+a^2) by ring]
      exact (abs_sub _ _).trans ((add_le_add
        (le_of_not_gt (fun h : f ∈ U ↦ hf (Or.inl h)))
        (le_of_not_gt (fun h : f ∈ V ↦ hf (Or.inr h)))).trans_eq (by ring))
    constructor
    · have hSub : {f | A a n f ≤ L} ⊆ {f | D a n f ≤ L+2*B} ∪ (U ∪ V) := by
        intro f hf
        by_cases hD : f ∈ U ∪ V
        · exact Or.inr hD
        · left
          change A a n f ≤ L at hf
          change D a n f ≤ L+2*B
          linarith only [hf,(abs_le.mp (hClose f hD)).1]
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hUV))
    · have hSub : {f | D a n f ≤ L} ⊆ {f | A a n f ≤ L+2*B} ∪ (U ∪ V) := by
        intro f hf
        by_cases hD : f ∈ U ∪ V
        · exact Or.inr hD
        · left
          change D a n f ≤ L at hf
          change A a n f ≤ L+2*B
          linarith only [hf,(abs_le.mp (hClose f hD)).2]
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hUV))
  constructor
  · intro h L ε hε
    have hHalf := ENNReal.half_pos hε.ne'
    obtain ⟨B,hC⟩ := hCompare (ε/2) hHalf
    obtain ⟨a,ha,hA⟩ := h (L+2*B) (ε/2) hHalf
    refine ⟨a,ha,?_⟩
    filter_upwards [hA] with n hn
    exact (hC a n L).2.trans ((add_le_add hn le_rfl).trans_eq (ENNReal.add_halves _))
  · intro h L ε hε
    have hHalf := ENNReal.half_pos hε.ne'
    obtain ⟨B,hC⟩ := hCompare (ε/2) hHalf
    obtain ⟨a,ha,hA⟩ := h (L+2*B) (ε/2) hHalf
    refine ⟨a,ha,?_⟩
    filter_upwards [hA] with n hn
    exact (hC a n L).1.trans ((add_le_add hn le_rfl).trans_eq (ENNReal.add_halves _))

/-- A common affine compensation cancels from the minimal jump cost. -/
theorem lineEnsembleLastPassageJumpCost_parabolic_translate (a : ℝ) (f : ℕ → C(ℝ,ℝ))
    (base n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassageJumpCost (parabolicAiryRankedPathTranslate a f) base n s t =
      lineEnsembleLastPassageJumpCost f base n (a+s) (a+t) := by
  unfold lineEnsembleLastPassageJumpCost
  simp only [lineEnsembleLastPassage_parabolic_translate a f base n hst,
    parabolicAiryRankedPathTranslate_apply]
  ring

/-- The origin error centered at the inverse-length shape for the
minimal jump cost. It includes the starting rank height through the
definition of the jump cost. -/
@[expose] def airyOriginJumpCostError (f : ℕ → C(ℝ,ℝ)) (L : ℝ) (n : ℕ) : ℝ :=
  lineEnsembleLastPassageJumpCost f 0 n (-L) 0-((n+1:ℕ):ℝ)/L

/-- The same gap-cost error with a canonical directional start and a
fixed terminal. -/
@[expose] def airyDirectionalJumpCostError (f : ℕ → C(ℝ,ℝ)) (x a : ℝ) (n : ℕ) : ℝ :=
  lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) a-
    ((n+1:ℕ):ℝ)/(airyCanonicalStartLength x n+a)

private theorem measurable_airyOriginJumpCostError (L : ℝ) (n : ℕ) :
    Measurable (fun f ↦ airyOriginJumpCostError f L n) := by
  let E (f : ℕ → C(ℝ,ℝ)) : (ℕ → C(ℝ,ℝ)) × ℝ × ℝ := (f,-L,0)
  have hE : Continuous E := continuous_id.prodMk continuous_const
  have hf₀ : Measurable (fun (f : ℕ → C(ℝ,ℝ)) ↦ f 0 0) :=
    (ContinuousMap.measurable_eval 0).comp (measurable_pi_apply (0:ℕ))
  have hfₙ : Measurable (fun (f : ℕ → C(ℝ,ℝ)) ↦ f n (-L)) :=
    (ContinuousMap.measurable_eval (-L)).comp (measurable_pi_apply n)
  have hm : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ lineEnsembleLastPassage f 0 n (-L) 0) :=
    ((continuous_lineEnsembleLastPassage 0 n).comp hE).measurable
  simp only [airyOriginJumpCostError,lineEnsembleLastPassageJumpCost,Nat.zero_add]
  exact ((hf₀.sub hfₙ).sub hm).sub_const _

private theorem airyDirectionalJumpCostError_translate (x a : ℝ) (n : ℕ)
    (hL : 0 < airyCanonicalStartLength x n+a) :
    (fun f ↦ airyDirectionalJumpCostError f x a n) =
      (fun f ↦ airyOriginJumpCostError f (airyCanonicalStartLength x n+a) n) ∘
        parabolicAiryRankedPathTranslate a := by
  funext f
  change airyDirectionalJumpCostError f x a n =
    airyOriginJumpCostError (parabolicAiryRankedPathTranslate a f) (airyCanonicalStartLength x n+a) n
  have hs : a+ -(airyCanonicalStartLength x n+a) = airySheetLastPassageStart x n := by
    unfold airyCanonicalStartLength
    ring
  rw [airyOriginJumpCostError,lineEnsembleLastPassageJumpCost_parabolic_translate a f 0 n
    (show -(airyCanonicalStartLength x n+a) ≤ 0 by linarith),hs,add_zero]
  rfl

theorem map_airyDirectionalJumpCostError_eq_origin (x a : ℝ) (n : ℕ)
    (hL : 0 < airyCanonicalStartLength x n+a) :
    parabolicAiryRankedPathLaw.map (fun f ↦ airyDirectionalJumpCostError f x a n) =
      parabolicAiryRankedPathLaw.map (fun f ↦ airyOriginJumpCostError f (airyCanonicalStartLength x n+a) n) := by
  rw [airyDirectionalJumpCostError_translate x a n hL,
    ← Measure.map_map (measurable_airyOriginJumpCostError _ _)
      (continuous_parabolicAiryRankedPathTranslate a).measurable,
    map_parabolicAiryRankedPathLaw_translate]

private theorem eventually_airyInverseLength_expansion {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∀ᶠ n in atTop, let L := airyCanonicalStartLength x n
      0 < L+a ∧ 0 ≤ ((n+1:ℕ):ℝ)/(L+a)-((n+1:ℕ):ℝ)/L+2*x*a ∧
        ((n+1:ℕ):ℝ)/(L+a)-((n+1:ℕ):ℝ)/L+2*x*a ≤ 1 := by
  let L := airyCanonicalStartLength x
  have hLong : Tendsto (fun n ↦ L n+a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_airyCanonicalStartLength_atTop hx)
  filter_upwards [hLong.eventually_ge_atTop (max 1 (2*x*a^2))] with n hn
  have hD : 0 < L n+a := (show (0:ℝ) < 1 by norm_num).trans_le ((le_max_left _ _).trans hn)
  have hL : 0 < L n := by
    unfold L airyCanonicalStartLength airySheetLastPassageStart
    rw [neg_neg]
    exact Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))
  have hSq : 2*x*(L n)^2 = ((n+1:ℕ):ℝ) := by
    unfold L airyCanonicalStartLength airySheetLastPassageStart
    rw [neg_neg,Real.sq_sqrt (div_nonneg (by positivity) (by positivity)),← mul_div_assoc,
      mul_comm (2*x),mul_div_cancel_right₀ _ (by positivity : 2*x ≠ 0)]
  change 0 < L n+a ∧ 0 ≤ ((n+1:ℕ):ℝ)/(L n+a)-((n+1:ℕ):ℝ)/L n+2*x*a ∧
    ((n+1:ℕ):ℝ)/(L n+a)-((n+1:ℕ):ℝ)/L n+2*x*a ≤ 1
  have he : ((n+1:ℕ):ℝ)/(L n+a)-((n+1:ℕ):ℝ)/L n+2*x*a = 2*x*a^2/(L n+a) := by
    rw [← hSq]
    field_simp [hL.ne',hD.ne']
    ring
  rw [he]
  exact ⟨hD,div_nonneg (by positivity) hD.le,
    (div_le_one hD).mpr ((le_max_right _ _).trans hn)⟩

/-- One-sided estimates on the actual origin jump cost suffice for the
nested directional increment. The left-terminal cutoff is uniform in
the fixed terminal shift, and the eventual depth can depend on it. -/
theorem airyEntrance_directional_growth_of_origin_jumpCost_bounds {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hTerminal : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | K < airyOriginJumpCostError f (airyCanonicalStartLength x n+y) n} ≤ ε)
    (hLeft : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, ∀ a < y, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyOriginJumpCostError f (airyCanonicalStartLength x n+a) n < -K} ≤ ε) :
    ∀ (L : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ a < y, ∀ᶠ n in atTop,
      parabolicAiryRankedPathLaw {f | airyEntranceRestoredIncrement f x a y n ≤ L} ≤ ε := by
  apply (airyEntrance_directional_growth_iff_jumpCost (x := x) y).mpr
  intro L ε hε
  let μ := parabolicAiryRankedPathLaw
  have hHalf := ENNReal.half_pos hε.ne'
  obtain ⟨B,hB⟩ := hTerminal (ε/2) hHalf
  obtain ⟨C,hC⟩ := hLeft (ε/2) hHalf
  let a := min (y-1) (y-(L+B+C+2)/(2*x))
  have hay : a < y := (min_le_left _ _).trans_lt (by linarith)
  have hGap : L+B+C+1 < 2*x*(y-a) := by
    have ha : a ≤ y-(L+B+C+2)/(2*x) := min_le_right _ _
    have h := (div_le_iff₀ (by positivity : 0 < 2*x)).mp
      (show (L+B+C+2)/(2*x) ≤ y-a by linarith)
    linarith only [h]
  refine ⟨a,hay,?_⟩
  filter_upwards [hB,hC a hay,eventually_airyInverseLength_expansion hx a,eventually_airyInverseLength_expansion hx y]
    with n hBU hCU ha hy
  let A (f : ℕ → C(ℝ,ℝ)) := airyDirectionalJumpCostError f x a n
  let Y (f : ℕ → C(ℝ,ℝ)) := airyDirectionalJumpCostError f x y n
  let U : Set (ℕ → C(ℝ,ℝ)) := {f | A f < -C}
  let V : Set (ℕ → C(ℝ,ℝ)) := {f | B < Y f}
  have mA : Measurable A := by
    change Measurable (fun f ↦ airyDirectionalJumpCostError f x a n)
    rw [airyDirectionalJumpCostError_translate x a n ha.1]
    exact (measurable_airyOriginJumpCostError _ _).comp
      (continuous_parabolicAiryRankedPathTranslate a).measurable
  have mY : Measurable Y := by
    change Measurable (fun f ↦ airyDirectionalJumpCostError f x y n)
    rw [airyDirectionalJumpCostError_translate x y n hy.1]
    exact (measurable_airyOriginJumpCostError _ _).comp
      (continuous_parabolicAiryRankedPathTranslate y).measurable
  have hU : μ U ≤ ε/2 := by
    change μ (A ⁻¹' Iio (-C)) ≤ _
    rw [← Measure.map_apply mA measurableSet_Iio,map_airyDirectionalJumpCostError_eq_origin x a n ha.1,
      Measure.map_apply (measurable_airyOriginJumpCostError _ _) measurableSet_Iio]
    exact hCU
  have hV : μ V ≤ ε/2 := by
    change μ (Y ⁻¹' Ioi B) ≤ _
    rw [← Measure.map_apply mY measurableSet_Ioi,map_airyDirectionalJumpCostError_eq_origin x y n hy.1,
      Measure.map_apply (measurable_airyOriginJumpCostError _ _) measurableSet_Ioi]
    exact hBU
  have hSub : {f | lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) a -
      lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) y ≤ L} ⊆ U ∪ V := by
    intro f hf
    by_contra h
    have hA : -C ≤ A f := le_of_not_gt (fun hu : f ∈ U ↦ h (Or.inl hu))
    have hY : Y f ≤ B := le_of_not_gt (fun hv : f ∈ V ↦ h (Or.inr hv))
    dsimp only [A,Y,airyDirectionalJumpCostError] at hA hY
    have ha₀ := ha.2.1
    have hy₁ := hy.2.2
    change lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) a -
      lineEnsembleLastPassageJumpCost f 0 n (airySheetLastPassageStart x n) y ≤ L at hf
    linarith only [hA,hY,ha₀,hy₁,hf,hGap,mul_sub (2*x) y a]
  exact (measure_mono hSub).trans ((measure_union_le U V).trans
    ((add_le_add hU hV).trans_eq (ENNReal.add_halves _)))

end HalfSpaceKPZ.Polymer
