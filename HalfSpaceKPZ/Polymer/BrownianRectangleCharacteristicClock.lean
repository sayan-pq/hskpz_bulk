module

public import HalfSpaceKPZ.Polymer.BrownianRectangleCanonicalClockBounds
public import HalfSpaceKPZ.Polymer.AiryTopOscillationTail
import Mathlib.Analysis.PSeries

/-! # Characteristic entrance clocks in Brownian rectangles

For two sources, the difference of the prefixes to a cut rank is
monotone in the cut time. Comparison with a source on each side of the
target source therefore tests the two characteristic clock tails at just
one time each.
-/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

/-- The normalized prefix to the cut rank, with the value of the cut line
subtracted. The affine normalization is the same as for the endpoint path. -/
@[expose] def brownianRectangleCenteredPrefix (x z : ℝ) (n k : ℕ) (f : ℕ → C(ℝ,ℝ)) : ℝ :=
  lineEnsembleLastPassage f k (n-k) (standardAiryEdgeBrownianSource x n) z -
    f k z + standardBrownianRectangleEndpointPath x n f (standardAiryEdgeBrownianSource x n)

theorem continuous_brownianRectangleCenteredPrefix (x z : ℝ) (n k : ℕ) :
    Continuous (brownianRectangleCenteredPrefix x z n k) :=
  (((continuous_lineEnsembleLastPassage k (n-k)).comp
    (continuous_id.prodMk (continuous_const (y := (standardAiryEdgeBrownianSource x n,z))))).sub
      ((continuous_eval_const z).comp (continuous_apply k))).add
        ((continuous_eval_const _).comp (continuous_standardBrownianRectangleEndpointPath x n))

/-- The centered prefix in the edge chart is the raw melon prefix of
DOV Proposition 6.1, with its affine correction. The raw time chart is
`N + 2*N^(2/3)*z` and the raw source is `2*N^(2/3)*x`. -/
theorem brownianRectangleCenteredPrefix_rescale (p : ℕ → C(ℝ≥0,ℝ)) (n k : ℕ)
    (x z : ℝ) (hsz : standardAiryEdgeBrownianSource x n ≤ z) :
    let N : ℝ := n+1
    let τ := 2*N^(2/3:ℝ)
    let W := lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 n 0
    brownianRectangleCenteredPrefix x z n k
      (brownianMelonRescaledPaths n N τ (N^(-(1/3):ℝ)) (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ)) p) =
      N^(-(1/3):ℝ)*(lineEnsembleLastPassage W k (n-k) (τ*x) (N+τ*z) - W k (N+τ*z)) +
        2*N^(1/3:ℝ)*x := by
  intro N τ W
  have hN : 0 < N := by dsimp [N]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hRaw : N+τ*standardAiryEdgeBrownianSource x n = τ*x := by
    change N+τ*(x-N/τ) = τ*x
    rw [mul_sub,mul_div_cancel₀ _ hτ.ne']
    ring
  rw [brownianRectangleCenteredPrefix,standardBrownianRectangleEndpointPath_apply_of_source_le _ _ _ le_rfl,
    lineEnsembleLastPassage_self]
  unfold brownianMelonRescaledPaths
  rw [lineEnsembleLastPassage_affineRescale W N hτ (Real.rpow_nonneg hN.le _) _ _ _ _ hsz,hRaw]
  simp only [lineEnsembleAffineRescale,ContinuousMap.coe_mk]
  change _ = N^(-(1/3):ℝ)*(lineEnsembleLastPassage W k (n-k) (τ*x) (N+τ*z) - W k (N+τ*z)) +
    2*N^(1/3:ℝ)*x
  ring

/-- The leading term of the centered prefix on the `√(k+1)` time scale. -/
@[expose] def brownianRectanglePrefixShape (x w : ℝ) : ℝ := 2*Real.sqrt (2*x)+2*x*w

private theorem endpoint_le_prefix_difference_at_clock (f : Paths) {n k : ℕ} (hk : k ≤ n)
    {x a y : ℝ} (hx : standardAiryEdgeBrownianSource x n ≤ y)
    (ha : standardAiryEdgeBrownianSource a n ≤ brownianRectangleRightmostClocks x y n f (k+1)) :
    let u := brownianRectangleRightmostClocks x y n f (k+1)
    standardBrownianRectangleEndpointPath x n f y - standardBrownianRectangleEndpointPath a n f y ≤
      brownianRectangleCenteredPrefix x u n k f - brownianRectangleCenteredPrefix a u n k f := by
  let q := rightmostLineEnsembleGeodesic f 0 n hx
  have hp := (isGreatest_rightmostLineEnsembleGeodesic f 0 n hx).1
  have hIndex : n+1-(k+1) = n-k := by omega
  have hClock : brownianRectangleRightmostClocks x y n f (k+1) = q ⟨n-k,by omega⟩ := by
    simp only [brownianRectangleRightmostClocks,dite_eq_left hx,lineEnsembleReverseJumpTimes,hIndex,q]
  let u := brownianRectangleRightmostClocks x y n f (k+1)
  have huy : u ≤ y := hClock.trans_le ((hp.1.1 (Fin.le_last _)).trans_eq hp.1.2.2)
  have hSplit := lineEnsembleLastPassage_eq_of_geodesic_occupied_point_at_depth f 0 k (n-k) n
    (by omega) hp.1 hp.2 (show q ⟨n-k,by omega⟩ ≤ u from hClock.ge)
    (show u ≤ q ⟨n-k+1,by omega⟩ from hClock.trans_le (hp.1.1 (by
      change n-k ≤ n-k+1
      omega)))
  have hOther := lineEnsembleLastPassage_through_point_le f 0 k (n-k) (u := u) ha huy
  simp only [Nat.zero_add,Nat.add_sub_of_le hk] at hSplit hOther
  rw [standardBrownianRectangleEndpointPath_apply_of_source_le x n f hx,
    standardBrownianRectangleEndpointPath_apply_of_source_le a n f (ha.trans huy)]
  simp only [brownianRectangleCenteredPrefix,
    standardBrownianRectangleEndpointPath_apply_of_source_le _ _ _ le_rfl,lineEnsembleLastPassage_self]
  dsimp only [u] at hSplit hOther
  linarith only [hSplit,hOther]

/-- A clock at or before the lower test time forces the full endpoint
increment in the source to lie below the corresponding prefix increment. -/
theorem brownianRectangle_endpoint_sub_le_prefix_sub_of_clock_le (f : ℕ → C(ℝ,ℝ)) {n k : ℕ} (hk : k ≤ n)
    {a x y z : ℝ} (hax : a ≤ x) (hx : standardAiryEdgeBrownianSource x n ≤ y)
    (hz : brownianRectangleRightmostClocks x y n f (k+1) ≤ z) :
    standardBrownianRectangleEndpointPath x n f y - standardBrownianRectangleEndpointPath a n f y ≤
      brownianRectangleCenteredPrefix x z n k f - brownianRectangleCenteredPrefix a z n k f := by
  let u := brownianRectangleRightmostClocks x y n f (k+1)
  have hs : standardAiryEdgeBrownianSource a n ≤ standardAiryEdgeBrownianSource x n :=
    sub_le_sub_right hax _
  have hsu : standardAiryEdgeBrownianSource x n ≤ u := by
    rw [show u = brownianRectangleRightmostClocks x y n f (k+1) from rfl,
      brownianRectangleRightmostClocks,dite_eq_left hx,lineEnsembleReverseJumpTimes]
    have hp := (isGreatest_rightmostLineEnsembleGeodesic f 0 n hx).1.1
    exact hp.2.1.symm.trans_le (hp.1 (Fin.zero_le _))
  have h := endpoint_le_prefix_difference_at_clock f hk hx (hs.trans hsu)
  have hOrder := lineEnsembleLastPassage_add_le_ordered f k (n-k) hs hsu hz
  unfold brownianRectangleCenteredPrefix at h ⊢
  dsimp only [u] at hOrder
  linarith only [h,hOrder]

/-- A clock at or after the upper test time forces the full endpoint
increment in the source to lie below the reversed prefix increment. -/
theorem brownianRectangle_endpoint_sub_le_prefix_sub_of_le_clock (f : ℕ → C(ℝ,ℝ)) {n k : ℕ} (hk : k ≤ n)
    {x b y z : ℝ} (hxb : x ≤ b) (hx : standardAiryEdgeBrownianSource x n ≤ y)
    (hb : standardAiryEdgeBrownianSource b n ≤ z)
    (hz : z ≤ brownianRectangleRightmostClocks x y n f (k+1)) :
    standardBrownianRectangleEndpointPath x n f y - standardBrownianRectangleEndpointPath b n f y ≤
      brownianRectangleCenteredPrefix x z n k f - brownianRectangleCenteredPrefix b z n k f := by
  have h := endpoint_le_prefix_difference_at_clock f hk hx (hb.trans hz)
  have hs : standardAiryEdgeBrownianSource x n ≤ standardAiryEdgeBrownianSource b n :=
    sub_le_sub_right hxb _
  have hOrder := lineEnsembleLastPassage_add_le_ordered f k (n-k) hs hb hz
  unfold brownianRectangleCenteredPrefix at h ⊢
  linarith only [h,hOrder]

private theorem exists_prefixShape_comparison_sources {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ a < x ∧ x < b ∧
      brownianRectanglePrefixShape x (-(1/Real.sqrt (2*x))-ε) <
        brownianRectanglePrefixShape a (-(1/Real.sqrt (2*x))-ε) ∧
      brownianRectanglePrefixShape x (-(1/Real.sqrt (2*x))+ε) <
        brownianRectanglePrefixShape b (-(1/Real.sqrt (2*x))+ε) := by
  let g (s : ℝ) := 2/(Real.sqrt (2*x)+Real.sqrt (2*s))
  have hS : 0 < Real.sqrt (2*x) := Real.sqrt_pos_of_pos (by positivity)
  have hG : ContinuousAt g x := by
    unfold g
    apply continuousAt_const.div
      ((continuous_const.add ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))).continuousAt)
    exact (add_pos hS hS).ne'
  have hAt : g x = 1/Real.sqrt (2*x) := by unfold g; field_simp; ring
  obtain ⟨δ,hδ,hδG⟩ := Metric.continuousAt_iff.mp hG ε hε
  let d := min (x/2) (δ/2)
  let a := x-d
  let b := x+d
  have hd : 0 < d := lt_min (half_pos hx) (half_pos hδ)
  have had : 0 < a := by unfold a; linarith only [min_le_left (x/2) (δ/2),hx]
  have hax : a < x := sub_lt_self _ hd
  have hxb : x < b := lt_add_of_pos_right _ hd
  have hGnear (s : ℝ) (h : |s-x| = d) : |g s - 1/Real.sqrt (2*x)| < ε := by
    have hs : dist s x < δ := by rw [Real.dist_eq,h]; exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    simpa only [Real.dist_eq,hAt] using hδG hs
  have habsA : |a-x| = d := by rw [show a-x = -d by unfold a; ring,abs_neg,abs_of_pos hd]
  have habsB : |b-x| = d := by rw [show b-x = d by unfold b; ring,abs_of_pos hd]
  have hDiff (s w : ℝ) (hs : 0 ≤ s) : brownianRectanglePrefixShape x w - brownianRectanglePrefixShape s w =
      2*(x-s)*(g s+w) := by
    have hD : 0 < Real.sqrt (2*x)+Real.sqrt (2*s) := add_pos_of_pos_of_nonneg hS (Real.sqrt_nonneg _)
    have h : Real.sqrt (2*x)-Real.sqrt (2*s) = (x-s)*g s := by
      rw [show (x-s)*g s = (2*(x-s))/(Real.sqrt (2*x)+Real.sqrt (2*s)) by unfold g; ring]
      apply (eq_div_iff hD.ne').mpr
      nlinarith only [Real.sq_sqrt (show 0 ≤ 2*x by positivity),Real.sq_sqrt (show 0 ≤ 2*s by positivity)]
    unfold brownianRectanglePrefixShape
    linear_combination 2*h
  refine ⟨a,b,had,hax,hxb,?_,?_⟩
  · apply sub_neg.mp
    rw [hDiff a _ had.le]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos (sub_pos.mpr hax))
      (by linarith only [(abs_lt.mp (hGnear a habsA)).2])
  · apply sub_neg.mp
    rw [hDiff b _ (hx.trans hxb).le]
    exact mul_neg_of_neg_of_pos (by linarith only [hxb] : 2*(x-b) < 0)
      (by linarith only [(abs_lt.mp (hGnear b habsB)).1])

/-- A summable bound for events indexed by entrance rank and rectangle
size. The size tends to infinity separately at each fixed rank. -/
@[expose] def BrownianRectangleSummableTail (E : ℕ → ℕ → Set (ℕ → C(ℝ,ℝ))) : Prop :=
  ∃ B : ℕ → ℝ≥0∞, (∑' k, B k) < ∞ ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    (standardAiryEdgeBrownianMelonLaw n).toMeasure (E k n) ≤ B k

theorem BrownianRectangleSummableTail.mono {E F : ℕ → ℕ → Set (ℕ → C(ℝ,ℝ))}
    (h : BrownianRectangleSummableTail F) (hEF : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, E k n ⊆ F k n) :
    BrownianRectangleSummableTail E := by
  obtain ⟨B,hB,hF⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [hF,hEF] with k hk hSub
  filter_upwards [hk,hSub] with n hn hEn
  exact (measure_mono hEn).trans hn

theorem BrownianRectangleSummableTail.union {E F : ℕ → ℕ → Set (ℕ → C(ℝ,ℝ))}
    (hE : BrownianRectangleSummableTail E) (hF : BrownianRectangleSummableTail F) :
    BrownianRectangleSummableTail (fun k n ↦ E k n ∪ F k n) := by
  obtain ⟨A,hA,hE⟩ := hE
  obtain ⟨B,hB,hF⟩ := hF
  refine ⟨fun k ↦ A k+B k,by rw [tsum_add]; exact ENNReal.add_lt_top.mpr ⟨hA,hB⟩,?_⟩
  filter_upwards [hE,hF] with k hkE hkF
  filter_upwards [hkE,hkF] with n hnE hnF
  exact (measure_union_le _ _).trans (add_le_add hnE hnF)

/-- Finitely many small ranks can be given the probability bound one. -/
theorem BrownianRectangleSummableTail.exists_bound {E : ℕ → ℕ → Set (ℕ → C(ℝ,ℝ))}
    (h : BrownianRectangleSummableTail E) :
    ∃ B : ℕ → ℝ≥0∞, (∑' k, B k) < ∞ ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (standardAiryEdgeBrownianMelonLaw n).toMeasure (E k n) ≤ B k := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  let C (k : ℕ) : ℝ := if k < K then 1 else 0
  have hC : Summable C := summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦
    ite_eq_right (fun hlt ↦ hk (Finset.mem_range.mpr hlt))
  refine ⟨fun k ↦ A k+ENNReal.ofReal (C k),
    by rw [tsum_add]; exact ENNReal.add_lt_top.mpr ⟨hA,hC.tsum_ofReal_lt_top⟩,fun k ↦ ?_⟩
  rcases lt_or_ge k K with hk | hk
  · exact Eventually.of_forall fun n ↦ prob_le_one.trans (by simp [C,hk])
  · exact (hK k hk).mono fun _ hn ↦ hn.trans le_self_add

theorem BrownianRectangleSummableTail.tsum_limsup_lt_top {E : ℕ → ℕ → Set (ℕ → C(ℝ,ℝ))}
    (h : BrownianRectangleSummableTail E) :
    (∑' k : ℕ, limsup (fun n : ℕ ↦ (standardAiryEdgeBrownianMelonLaw n).toMeasure (E k n)) atTop) < ∞ := by
  obtain ⟨B,hB,h⟩ := h.exists_bound
  exact (tsum_le_tsum fun k ↦ limsup_le_of_le (h := h k)).trans_lt hB

private theorem exp_neg_sqrt_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.exp (-(a*Real.sqrt (((k+1:ℕ):ℝ)))) ≤ (24/a^4)*(1/((k:ℝ)+1)^2) := by
  let R := Real.sqrt (((k+1:ℕ):ℝ))
  have hR : 0 < R := Real.sqrt_pos_of_pos (by positivity)
  have h4 : (a*R)^4 = a^4*((k:ℝ)+1)^2 := by
    rw [mul_pow,show R^4 = (R^2)^2 by ring,Real.sq_sqrt (by positivity),Nat.cast_add,Nat.cast_one]
  have hExp : (a*R)^4/24 ≤ Real.exp (a*R) := by
    simpa only [show (↑(Nat.factorial 4):ℝ) = 24 by norm_num [Nat.factorial]] using
      Real.pow_div_factorial_le_exp (a*R) (mul_nonneg ha.le hR.le) 4
  rw [Real.exp_neg]
  calc
    _ ≤ ((a*R)^4/24)⁻¹ := inv_anti₀ (by positivity) hExp
    _ = _ := by rw [h4]; field_simp

/-- The endpoint terms in the clock comparison have summable deviations
on the root-rank scale. This uses only the established top-path limit
and its one-point exponential tails. -/
theorem brownianRectangle_endpoint_summableTail {x η : ℝ} (hx : 0 ≤ x) (hη : 0 < η) (y : ℝ) :
    BrownianRectangleSummableTail (fun k n ↦ {f | η*Real.sqrt (((k+1:ℕ):ℝ)) <
      |standardBrownianRectangleEndpointPath x n f y|}) := by
  let a := η/2
  let b := (airyKernel 0 0/2)*a
  have ha : 0 < a := half_pos hη
  have hb : 0 < b := mul_pos (half_pos airyKernel_zero_pos) ha
  let C := Real.exp airyDiagonalExponentialIntegral*(24/a^4)+24/b^4
  have hC : 0 < C := by unfold C; positivity
  let B (k : ℕ) := ENNReal.ofReal ((C+1)*(1/((k:ℝ)+1)^2))
  have hPow : Summable (fun k : ℕ ↦ (1:ℝ)/((k:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ (1:ℝ)/(n:ℝ)^2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  have hEval := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_standardBrownianRectangleEndpointPathLaw x hx) (continuous_eval_const y)
  let R (k : ℕ) := Real.sqrt (((k+1:ℕ):ℝ))
  have hR : Tendsto R atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨B,(hPow.mul_left (C+1)).tsum_ofReal_lt_top,?_⟩
  filter_upwards [(hR.const_mul_atTop ha).eventually_gt_atTop ((y-x)^2)] with k hk
  let F : Set ℝ := {u | η*R k ≤ |u|}
  have cF : IsClosed F := isClosed_le continuous_const continuous_abs
  have hLim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hEval cF
  have hMass : ((parabolicAiryRankedPathLaw.toProbabilityMeasure.map (shiftedTopPath x)).map
      (fun f : C(ℝ,ℝ) ↦ f y)).toMeasure F ≤ ENNReal.ofReal (C*(1/((k:ℝ)+1)^2)) := by
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_eval_const y).measurable (continuous_shiftedTopPath x).measurable]
    simp only [Measure.coe_toProbabilityMeasure]
    rw [parabolicAiryRankedPathLaw_eq_map,Measure.map_map
      ((continuous_eval_const y).measurable.comp (continuous_shiftedTopPath x).measurable)
      measurable_parabolicAiryRankedPathShift]
    rw [Measure.map_apply (((continuous_eval_const y).measurable.comp
      (continuous_shiftedTopPath x).measurable).comp measurable_parabolicAiryRankedPathShift) cF.measurableSet]
    have hRk : 0 < R k := Real.sqrt_pos_of_pos (by positivity)
    have hInc : ((fun f : C(ℝ,ℝ) ↦ f y) ∘ shiftedTopPath x ∘ parabolicAiryRankedPathShift) ⁻¹' F ⊆
        {f | a*R k < f 0 (y-x)} ∪ {f | f 0 (y-x) ≤ -(a*R k)} := by
      intro f hf
      change η*R k ≤ |parabolicAiryRankedPathShift f 0 (y-x)| at hf
      rw [parabolicAiryRankedPathShift_apply] at hf
      by_contra h
      have hLo : f 0 (y-x)-(y-x)^2 > -(η*R k) := by
        have h' : -(a*R k) < f 0 (y-x) := lt_of_not_ge fun hy ↦ h (Or.inr hy)
        dsimp only [a] at hk h'
        linarith only [hk,h']
      have hHi : f 0 (y-x)-(y-x)^2 < η*R k := by
        have h' : f 0 (y-x) ≤ a*R k := le_of_not_gt fun hy ↦ h (Or.inl hy)
        dsimp only [a] at h'
        linarith only [h',sq_nonneg (y-x),mul_pos hη hRk]
      exact hf.not_gt (abs_lt.mpr ⟨hLo,hHi⟩)
    obtain ⟨hHi,hLo⟩ := airyTop_oneTime_exponentialTails (y-x) (a*R k) (mul_nonneg ha.le hRk.le)
    refine (measure_mono hInc).trans ((measure_union_le _ _).trans ((add_le_add hHi hLo).trans ?_))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [sub_eq_add_neg,Real.exp_add,show -(airyKernel 0 0/2)*(a*R k) = -(b*R k) by unfold b; ring]
    calc
      _ ≤ Real.exp airyDiagonalExponentialIntegral*((24/a^4)*(1/((k:ℝ)+1)^2)) +
        (24/b^4)*(1/((k:ℝ)+1)^2) := add_le_add
          (mul_le_mul_of_nonneg_left (exp_neg_sqrt_le ha k) (Real.exp_pos _).le) (exp_neg_sqrt_le hb k)
      _ = _ := by unfold C; ring
  have hLt : ENNReal.ofReal (C*(1/((k:ℝ)+1)^2)) < B k := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (C+1)*(1/((k:ℝ)+1)^2))).mpr
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) (by positivity)
  filter_upwards [eventually_lt_of_limsup_lt (hLim.trans_lt (hMass.trans_lt hLt))] with n hn
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_eval_const y).measurable
      (continuous_standardBrownianRectangleEndpointPath x n).measurable,
    Measure.map_apply ((continuous_eval_const y).measurable.comp
      (continuous_standardBrownianRectangleEndpointPath x n).measurable) cF.measurableSet] at hn
  have hSub : {f : Paths | η*R k < |standardBrownianRectangleEndpointPath x n f y|} ⊆
      ((fun f : C(ℝ,ℝ) ↦ f y) ∘ standardBrownianRectangleEndpointPath x n) ⁻¹' F :=
    fun f hf ↦ show η*R k ≤ |standardBrownianRectangleEndpointPath x n f y| from
      (show η*R k < |standardBrownianRectangleEndpointPath x n f y| from hf).le
  exact (measure_mono hSub).trans hn.le

/-- The pointwise centered-prefix estimate of DOV Proposition 6.1. Here
the test time is a fixed multiple of the square root of the entrance rank. -/
@[expose] def BrownianRectanglePrefixShapeTails : Prop :=
  ∀ x : ℝ, 0 < x → ∀ w η : ℝ, 0 < η →
    BrownianRectangleSummableTail (fun k n ↦ {f |
      η*Real.sqrt (((k+1:ℕ):ℝ)) < |brownianRectangleCenteredPrefix x
        (w*Real.sqrt (((k+1:ℕ):ℝ))) n k f -
          brownianRectanglePrefixShape x w*Real.sqrt (((k+1:ℕ):ℝ))|})

/-- The fixed-rank and fixed-cut prefix limit of DOV Lemma 6.2 in the
edge chart. The deterministic `2*x*z` correction is subtracted before
taking the limit in the rectangle size. -/
@[expose] def BrownianRectanglePrefixWeakLimits : Prop :=
  ∀ x : ℝ, 0 < x → ∀ (z : ℝ) (k : ℕ),
    Tendsto (fun n : ℕ ↦ (standardAiryEdgeBrownianMelonLaw n).map
      (fun f ↦ brownianRectangleCenteredPrefix x z n k f - 2*x*z)) atTop
      (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map
        (fun f ↦ lineEnsembleLastPassage f 0 k 0 x)))

/-- The root-rank consequence of DOV Theorem 6.3 for passage across a
fixed compact interval of the canonical parabolic Airy line ensemble. -/
@[expose] def AiryCompactLastPassageShapeTails : Prop :=
  ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η →
    (∑' k : ℕ, parabolicAiryRankedPathLaw {f |
      η*Real.sqrt (((k+1:ℕ):ℝ)) ≤ |lineEnsembleLastPassage f 0 k 0 x -
        2*Real.sqrt (2*x)*Real.sqrt (((k+1:ℕ):ℝ))|}) < ∞

/-- The prefix weak limit and the Airy last-passage tail bound give the
summable two-limit prefix estimate used in the clock comparison. -/
theorem brownianRectanglePrefixShapeTails_of_airyLastPassage
    (hWeak : BrownianRectanglePrefixWeakLimits) (hAiry : AiryCompactLastPassageShapeTails) :
    BrownianRectanglePrefixShapeTails := by
  intro x hx w η hη
  let R (k : ℕ) := Real.sqrt (((k+1:ℕ):ℝ))
  let F (k : ℕ) : Set ℝ := {u | η*R k ≤ |u - 2*Real.sqrt (2*x)*R k|}
  let E (k : ℕ) : Set Paths := (fun f ↦ lineEnsembleLastPassage f 0 k 0 x) ⁻¹' F k
  let P (k n : ℕ) (f : Paths) := brownianRectangleCenteredPrefix x (w*R k) n k f - 2*x*(w*R k)
  let B (k : ℕ) := parabolicAiryRankedPathLaw (E k) + ENNReal.ofReal ((1/2:ℝ)^k)
  have hB : (∑' k, B k) < ∞ := by
    rw [tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hAiry x hx η hη,
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).tsum_ofReal_lt_top⟩
  refine ⟨B,hB,Eventually.of_forall fun k ↦ ?_⟩
  have cF : IsClosed (F k) := isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have mEval : Measurable (fun f : Paths ↦ lineEnsembleLastPassage f 0 k 0 x) :=
    ((continuous_lineEnsembleLastPassage 0 k).comp
      (continuous_id.prodMk (continuous_const (y := (0,x))))).measurable
  have hLim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hWeak x hx (w*R k) k) cF
  rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure,
    Measure.map_apply mEval cF.measurableSet] at hLim
  have hLt : parabolicAiryRankedPathLaw (E k) < B k := ENNReal.lt_add_right (measure_ne_top _ _)
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  filter_upwards [eventually_lt_of_limsup_lt (hLim.trans_lt hLt)] with n hn
  have mP : Measurable (P k n) :=
    ((continuous_brownianRectangleCenteredPrefix x (w*R k) n k).sub continuous_const).measurable
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply mP cF.measurableSet] at hn
  refine (measure_mono (t := (P k n) ⁻¹' F k) ?_).trans hn.le
  intro f hf
  change η*R k ≤ |P k n f - 2*Real.sqrt (2*x)*R k|
  have hIdentity : P k n f - 2*Real.sqrt (2*x)*R k =
      brownianRectangleCenteredPrefix x (w*R k) n k f - brownianRectanglePrefixShape x w*R k := by
    unfold P brownianRectanglePrefixShape
    ring
  rw [hIdentity]
  exact hf.le

/-- The pointwise part of DOV Lemma 7.1 follows from the centered-prefix
estimate. Each of the two clock tails uses only two prefix values and
two endpoint values in the same Brownian environment. -/
theorem brownianRectangle_characteristicClock_summableTail_of_prefixShape
    (hShape : BrownianRectanglePrefixShapeTails) {x : ℝ} (hx : 0 < x) (y : ℝ)
    {ε : ℝ} (hε : 0 < ε) : BrownianRectangleSummableTail (fun k n ↦ {f |
      ε < dist (brownianRectangleRightmostClocks x y n f (k+1)/Real.sqrt (((k+1:ℕ):ℝ)))
        (-(1/Real.sqrt (2*x)))}) := by
  let c := -(1/Real.sqrt (2*x))
  let lo := c-ε
  let hi := c+ε
  obtain ⟨a,b,ha,hax,hxb,hLo,hHi⟩ := exists_prefixShape_comparison_sources hx hε
  let m₁ := brownianRectanglePrefixShape a lo - brownianRectanglePrefixShape x lo
  let m₂ := brownianRectanglePrefixShape b hi - brownianRectanglePrefixShape x hi
  have hm₁ : 0 < m₁ := sub_pos.mpr hLo
  have hm₂ : 0 < m₂ := sub_pos.mpr hHi
  let η := min m₁ m₂/8
  have hη : 0 < η := div_pos (lt_min hm₁ hm₂) (by norm_num)
  have hMargin₁ : 4*η < m₁ := by
    unfold η
    linarith only [min_le_left m₁ m₂,hm₁]
  have hMargin₂ : 4*η < m₂ := by
    unfold η
    linarith only [min_le_right m₁ m₂,hm₂]
  let R (k : ℕ) := Real.sqrt (((k+1:ℕ):ℝ))
  let E (s : ℝ) (k n : ℕ) : Set Paths := {f | η*R k < |standardBrownianRectangleEndpointPath s n f y|}
  let P (s w : ℝ) (k n : ℕ) : Set Paths := {f | η*R k <
    |brownianRectangleCenteredPrefix s (w*R k) n k f - brownianRectanglePrefixShape s w*R k|}
  have hEL := brownianRectangle_endpoint_summableTail ha.le hη y
  have hEX := brownianRectangle_endpoint_summableTail hx.le hη y
  have hER := brownianRectangle_endpoint_summableTail (hx.trans hxb).le hη y
  have hPL := hShape a ha lo η hη
  have hPXL := hShape x hx lo η hη
  have hPXR := hShape x hx hi η hη
  have hPR := hShape b (hx.trans hxb) hi η hη
  have hUnion : BrownianRectangleSummableTail (fun k n ↦
      ((E a k n ∪ E x k n) ∪ (P a lo k n ∪ P x lo k n)) ∪
      ((E x k n ∪ E b k n) ∪ (P x hi k n ∪ P b hi k n))) :=
    ((hEL.union hEX).union (hPL.union hPXL)).union ((hEX.union hER).union (hPXR.union hPR))
  apply hUnion.mono
  filter_upwards [] with k
  have hR : 0 < R k := Real.sqrt_pos_of_pos (by positivity)
  filter_upwards [eventually_ge_atTop k,(tendsto_standardAiryEdgeBrownianSource x).eventually_le_atBot y,
    (tendsto_standardAiryEdgeBrownianSource b).eventually_le_atBot (hi*R k)] with n hk hs hb
  intro f hf
  let u := brownianRectangleRightmostClocks x y n f (k+1)
  change ε < dist (u/R k) c at hf
  have hOutside : u < lo*R k ∨ hi*R k < u := by
    by_contra! hIn
    rw [Real.dist_eq] at hf
    have hL := (le_div_iff₀ hR).mpr hIn.1
    have hU := (div_le_iff₀ hR).mpr hIn.2
    exact hf.not_ge (abs_le.mpr ⟨by unfold lo at hL; linarith only [hL],
      by unfold hi at hU; linarith only [hU]⟩)
  have hEBound (s : ℝ) (h : f ∉ E s k n) : |standardBrownianRectangleEndpointPath s n f y| ≤ η*R k :=
    le_of_not_gt h
  have hPBound (s w : ℝ) (h : f ∉ P s w k n) :
      |brownianRectangleCenteredPrefix s (w*R k) n k f - brownianRectanglePrefixShape s w*R k| ≤ η*R k :=
    le_of_not_gt h
  rcases hOutside with hEarly | hLate
  · left
    by_contra hBad
    simp only [mem_union,not_or] at hBad
    have hAt := brownianRectangle_endpoint_sub_le_prefix_sub_of_clock_le f hk hax.le hs hEarly.le
    have hE₁ := abs_le.mp (hEBound a hBad.1.1)
    have hE₂ := abs_le.mp (hEBound x hBad.1.2)
    have hP₁ := abs_le.mp (hPBound a lo hBad.2.1)
    have hP₂ := abs_le.mp (hPBound x lo hBad.2.2)
    have hGap := mul_lt_mul_of_pos_right hMargin₁ hR
    dsimp only [m₁] at hGap
    linarith only [hGap,hAt,hE₁.2,hE₂.1,hP₁.1,hP₂.2]
  · right
    by_contra hBad
    simp only [mem_union,not_or] at hBad
    have hAt := brownianRectangle_endpoint_sub_le_prefix_sub_of_le_clock f hk hxb.le hs hb hLate.le
    have hE₁ := abs_le.mp (hEBound x hBad.1.1)
    have hE₂ := abs_le.mp (hEBound b hBad.1.2)
    have hP₁ := abs_le.mp (hPBound x hi hBad.2.1)
    have hP₂ := abs_le.mp (hPBound b hi hBad.2.2)
    have hGap := mul_lt_mul_of_pos_right hMargin₂ hR
    dsimp only [m₂] at hGap
    linarith only [hGap,hAt,hE₁.1,hE₂.2,hP₁.2,hP₂.1]

private theorem BrownianRectangleSummableTail.biUnion {ι : Type*} (T : Finset ι)
    (E : ι → ℕ → ℕ → Set Paths) (h : ∀ i ∈ T, BrownianRectangleSummableTail (E i)) :
    BrownianRectangleSummableTail (fun k n ↦ ⋃ i ∈ T, E i k n) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 0,by simp,Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by simp⟩
  | insert i T hi ih =>
    have hI := h i (Finset.mem_insert_self i T)
    have hT := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    apply (hI.union hT).mono
    apply Eventually.of_forall fun k ↦ Eventually.of_forall fun n ↦ ?_
    intro f hf
    obtain ⟨j,hj,hfj⟩ := mem_iUnion₂.mp hf
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl hfj
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,hfj⟩)

/-- The compact-uniform clock estimate of DOV Lemma 7.1, conditional on
the centered-prefix estimate. Compactness gives finitely many source
intervals. In each interval the two opposite corners bound every clock
by monotonicity in the source and terminal time. -/
theorem brownianRectangle_characteristicClock_compact_summableTail_of_prefixShape
    (hShape : BrownianRectanglePrefixShapeTails) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hPositive : ∀ p ∈ K, 0 < p.1) {ε : ℝ} (hε : 0 < ε) :
    BrownianRectangleSummableTail (fun k n ↦ {f | ∃ p ∈ K,
      ε < dist (brownianRectangleRightmostClocks p.1 p.2 n f (k+1)/Real.sqrt (((k+1:ℕ):ℝ)))
        (-(1/Real.sqrt (2*p.1)))}) := by
  classical
  let c (x : ℝ) := -(1/Real.sqrt (2*x))
  have hLocal (p : K) : ∃ a b : ℝ, 0 < a ∧ p.val.1 ∈ Ioo a b ∧
      ∀ x ∈ Icc a b, |c x-c p.val.1| < ε/4 := by
    have hp := hPositive p.val p.property
    have hC : ContinuousAt c p.val.1 :=
      (continuousAt_const.div
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
        (Real.sqrt_pos_of_pos (by positivity : 0 < 2*p.val.1)).ne').neg
    obtain ⟨δ,hδ,hClose⟩ := Metric.continuousAt_iff.mp hC (ε/4) (by positivity)
    let r := min (p.val.1/2) (δ/2)
    have hr : 0 < r := lt_min (half_pos hp) (half_pos hδ)
    refine ⟨p.val.1-r,p.val.1+r,?_,⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩,fun x hx ↦ ?_⟩
    · have h := min_le_left (p.val.1/2) (δ/2)
      linarith only [show r ≤ p.val.1/2 from h,hp]
    · have hDist : dist x p.val.1 < δ := by
        rw [Real.dist_eq]
        apply (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩ : |x-p.val.1| ≤ r).trans_lt
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      simpa only [Real.dist_eq] using hClose hDist
  choose a b ha hCenter hRange using hLocal
  obtain ⟨y₁,hy₁⟩ := hK.bddBelow_image continuous_snd.continuousOn
  obtain ⟨y₂,hy₂⟩ := hK.bddAbove_image continuous_snd.continuousOn
  let U (i : K) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (a i) (b i)
  obtain ⟨T,hCover⟩ := hK.elim_finite_subcover U (fun _ ↦ isOpen_Ioo.preimage continuous_fst)
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p,hp⟩,hCenter ⟨p,hp⟩⟩)
  let R (k : ℕ) := Real.sqrt (((k+1:ℕ):ℝ))
  let E (i : K) (k n : ℕ) : Set Paths :=
    {f | ε/2 < dist (brownianRectangleRightmostClocks (a i) y₁ n f (k+1)/R k) (c (a i))} ∪
    {f | ε/2 < dist (brownianRectangleRightmostClocks (b i) y₂ n f (k+1)/R k) (c (b i))}
  have hE (i : K) : BrownianRectangleSummableTail (E i) :=
    (brownianRectangle_characteristicClock_summableTail_of_prefixShape hShape (ha i) y₁ (half_pos hε)).union
      (brownianRectangle_characteristicClock_summableTail_of_prefixShape hShape
        ((ha i).trans ((hCenter i).1.trans (hCenter i).2)) y₂ (half_pos hε))
  apply (BrownianRectangleSummableTail.biUnion T E (fun i _ ↦ hE i)).mono
  apply Eventually.of_forall fun k ↦ Eventually.of_forall fun n ↦ ?_
  intro f hf
  obtain ⟨p,hp,hFar⟩ := hf
  obtain ⟨i,hiT,hi⟩ := mem_iUnion₂.mp (hCover hp)
  change p.1 ∈ Ioo (a i) (b i) at hi
  refine mem_iUnion₂.mpr ⟨i,hiT,?_⟩
  by_contra hBad
  simp only [E,mem_union,mem_ofPred_eq,not_or,not_lt] at hBad
  have hR : 0 < R k := Real.sqrt_pos_of_pos (by positivity)
  have hLower := div_le_div_of_nonneg_right
    (brownianRectangleRightmostClocks_mono_endpoints hi.1.le (hy₁ ⟨p,hp,rfl⟩) n f (k+1)) hR.le
  have hUpper := div_le_div_of_nonneg_right
    (brownianRectangleRightmostClocks_mono_endpoints hi.2.le (hy₂ ⟨p,hp,rfl⟩) n f (k+1)) hR.le
  have hab : a i ≤ b i := hi.1.le.trans hi.2.le
  have haClose := abs_lt.mp (hRange i (a i) ⟨le_rfl,hab⟩)
  have hbClose := abs_lt.mp (hRange i (b i) ⟨hab,le_rfl⟩)
  have hpClose := abs_lt.mp (hRange i p.1 ⟨hi.1.le,hi.2.le⟩)
  rw [Real.dist_eq] at hFar
  rw [Real.dist_eq,Real.dist_eq] at hBad
  have hLowerGood := (abs_le.mp hBad.1).1
  have hUpperGood := (abs_le.mp hBad.2).2
  change ε < |brownianRectangleRightmostClocks p.1 p.2 n f (k+1)/R k - c p.1| at hFar
  exact hFar.not_ge (abs_le.mpr ⟨by linarith only [hLower,hLowerGood,haClose.1,hpClose.2],
    by linarith only [hUpper,hUpperGood,hbClose.2,hpClose.1]⟩)

/-- DOV Lemma 7.1 in the Brownian edge chart, given the fixed-cut prefix
limit of Lemma 6.2 and the compact Airy shape bound from Theorem 6.3.
Tightness holds for the whole clock vector at each fixed source and
target, and uses neither of the two estimates. -/
theorem brownianRectangle_characteristicClock_limsup_and_tightness_of_airyLastPassage
    (hWeak : BrownianRectanglePrefixWeakLimits) (hShape : AiryCompactLastPassageShapeTails) :
    (∀ (K : Set (ℝ × ℝ)), IsCompact K → (∀ p ∈ K, 0 < p.1) → ∀ ε : ℝ, 0 < ε →
      (∑' k : ℕ, limsup (fun n : ℕ ↦ (standardAiryEdgeBrownianMelonLaw n).toMeasure {f |
        ∃ p ∈ K, ε < dist
          (brownianRectangleRightmostClocks p.1 p.2 n f (k+1)/Real.sqrt (((k+1:ℕ):ℝ)))
          (-(1/Real.sqrt (2*p.1)))}) atTop) < ∞) ∧
    ∀ (x y : ℝ), 0 < x → IsTightMeasureSet (range fun n ↦
      (standardAiryEdgeBrownianMelonLaw n).toMeasure.map (brownianRectangleRightmostClocks x y n)) := by
  refine ⟨fun K hK hPos ε hε ↦ ?_,fun _ y hx ↦ isTightMeasureSet_brownianRectangleRightmostClocks hx y⟩
  exact (brownianRectangle_characteristicClock_compact_summableTail_of_prefixShape
    (brownianRectanglePrefixShapeTails_of_airyLastPassage hWeak hShape) hK hPos hε).tsum_limsup_lt_top

end HalfSpaceKPZ.Polymer
