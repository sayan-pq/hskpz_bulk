import AHPortCompat
import AggarwalHuang.RecenteringBoundarySandwich

/-!
# The good-boundary squeeze of Proposition 20.1

This module applies Section 20.3 once its rank rigidity estimates and the
nested resampling identity for a finite bridge block are supplied.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Airy SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

def topProfileEvent (m : ℕ) (T : ℝ) (h : ℕ → ℝ → ℝ) (e : ℕ → ℝ) (d : ℝ) :
    Set Ensemble :=
  {L | (∀ i ≤ m, ∀ t ∈ ({-T, T} : Set ℝ), |L i t - h i t| ≤ e i) ∧
    ∀ t ∈ Icc (-T) T, |L (m + 1) t - h (m + 1) t| ≤ d}

theorem measurableSet_topProfileEvent (m : ℕ) (T : ℝ) (h : ℕ → ℝ → ℝ)
    (e : ℕ → ℝ) (d : ℝ) : MeasurableSet (topProfileEvent m T h e d) := by
  have hEq : topProfileEvent m T h e d =
      (⋂ i : {i // i ≤ m}, ⋂ t : ({-T, T} : Set ℝ), {L : Ensemble | |L i t - h i t| ≤ e i}) ∩
      (⋂ t : Icc (-T) T, {L : Ensemble | |L (m + 1) t - h (m + 1) t| ≤ d}) := by
    ext L
    simp only [topProfileEvent, mem_setOf_eq, mem_inter_iff, mem_iInter, Subtype.forall]
  have hClosed (i : ℕ) (t D : ℝ) :
      IsClosed {L : Ensemble | |L i t - h i t| ≤ D} :=
    isClosed_le ((((continuous_eval_const t).comp (continuous_apply i)).sub continuous_const).abs)
      continuous_const
  rw [hEq]
  exact ((isClosed_iInter fun i : {i // i ≤ m} =>
      isClosed_iInter fun t : ({-T, T} : Set ℝ) => hClosed i t (e i)).inter
    (isClosed_iInter fun t : Icc (-T) T => hClosed (m + 1) t d)).measurableSet

def prop20BridgeGood (n : ℕ) : Set Ensemble :=
  topProfileEvent (prop20SmallBottom n) (prop20Radius n) airyReferenceHeight
    (prop20SandwichEndpointError n) (prop20SmallFloorError n)

def prop20CurveScale (lower : Bool) (n : ℕ) : ℝ :=
  if lower then 1 + prop20CurvaturePerturbation n else 1 - prop20CurvaturePerturbation n

def prop20VerticalShift (lower : Bool) (n : ℕ) : ℝ :=
  if lower then -prop20SandwichShift n else prop20SandwichShift n

def prop20MovedAiry (lower : Bool) (n : ℕ) (L : Ensemble) : Ensemble :=
  affineShift 0 (prop20VerticalShift lower n) (parabolicRescale (prop20CurveScale lower n) L)

theorem measurable_prop20MovedAiry (lower : Bool) (n : ℕ) : Measurable (prop20MovedAiry lower n) :=
  (measurable_affineShift _ _).comp (measurable_parabolicRescale _)

def prop20AirySandwichGood (lower : Bool) (n : ℕ) : Set Ensemble :=
  topProfileEvent (prop20SmallBottom n) (prop20Radius n)
    (fun i t => curvedAiryReferenceHeight (prop20CurveScale lower n) i t + prop20VerticalShift lower n)
    (prop20SandwichEndpointError n) (prop20SandwichEndpointError n (prop20SmallBottom n + 1))

private theorem prop20SandwichEndpointError_nonneg (n i : ℕ) :
    0 ≤ prop20SandwichEndpointError n i := by
  have h : 1 ≤ prop20Size n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  unfold prop20SandwichEndpointError
  exact mul_nonneg (pow_nonneg (Real.log_nonneg h) _) (Real.rpow_nonneg (by positivity) _)

private theorem prop20AirySandwichGood_nonempty (lower : Bool) (n : ℕ) :
    (prop20AirySandwichGood lower n).Nonempty := by
  let L : Ensemble := fun i =>
    ⟨fun t => curvedAiryReferenceHeight (prop20CurveScale lower n) i t + prop20VerticalShift lower n, by
      unfold curvedAiryReferenceHeight
      fun_prop⟩
  refine ⟨L, ⟨fun i _ t _ => ?_, fun t _ => ?_⟩⟩
  all_goals
    dsimp only [L, ContinuousMap.coe_mk]
    simp only [sub_self, abs_zero]
    exact prop20SandwichEndpointError_nonneg _ _

private theorem eventually_prop20_boundaries_ordered :
    ∀ᶠ n in atTop,
      (∀ L ∈ prop20AirySandwichGood true n, ∀ Z ∈ prop20BridgeGood n,
        (∀ i ≤ prop20SmallBottom n, L i (-prop20Radius n) ≤ Z i (-prop20Radius n)) ∧
        (∀ i ≤ prop20SmallBottom n, L i (prop20Radius n) ≤ Z i (prop20Radius n)) ∧
        (∀ t ∈ Icc (-prop20Radius n) (prop20Radius n), L (prop20SmallBottom n + 1) t ≤
          Z (prop20SmallBottom n + 1) t)) ∧
      (∀ Z ∈ prop20BridgeGood n, ∀ U ∈ prop20AirySandwichGood false n,
        (∀ i ≤ prop20SmallBottom n, Z i (-prop20Radius n) ≤ U i (-prop20Radius n)) ∧
        (∀ i ≤ prop20SmallBottom n, Z i (prop20Radius n) ≤ U i (prop20Radius n)) ∧
        (∀ t ∈ Icc (-prop20Radius n) (prop20Radius n), Z (prop20SmallBottom n + 1) t ≤
          U (prop20SmallBottom n + 1) t)) := by
  filter_upwards [eventually_prop20_sandwich_order] with n hn
  have order (L Z U : Ensemble) (hL : L ∈ prop20AirySandwichGood true n)
      (hZ : Z ∈ prop20BridgeGood n) (hU : U ∈ prop20AirySandwichGood false n) :=
    hn L Z U (fun i hi t ht => ⟨hZ.1 i hi t ht, by
      simpa only [prop20CurveScale, prop20VerticalShift, if_true, sub_eq_add_neg] using hL.1 i hi t ht,
      hU.1 i hi t ht⟩) (fun t ht => ⟨hZ.2 t ht, by
      simpa only [prop20CurveScale, prop20VerticalShift, if_true, sub_eq_add_neg] using hL.2 t ht,
      hU.2 t ht⟩)
  constructor
  · intro L hL Z hZ
    obtain ⟨U, hU⟩ := prop20AirySandwichGood_nonempty false n
    obtain ⟨hEnd, hFloor⟩ := order L Z U hL hZ hU
    exact ⟨fun i hi => (hEnd i hi _ (mem_insert _ _)).1,
      fun i hi => (hEnd i hi _ (mem_insert_of_mem _ (mem_singleton _))).1,
      fun t ht => (hFloor t ht).1⟩
  · intro Z hZ U hU
    obtain ⟨L, hL⟩ := prop20AirySandwichGood_nonempty true n
    obtain ⟨hEnd, hFloor⟩ := order L Z U hL hZ hU
    exact ⟨fun i hi => (hEnd i hi _ (mem_insert _ _)).2,
      fun i hi => (hEnd i hi _ (mem_insert_of_mem _ (mem_singleton _))).2,
      fun t ht => (hFloor t ht).2⟩

theorem eventually_sitesInProp20SmallBlock {k : ℕ} (sites : Fin k → ℕ × ℝ) :
    ∀ᶠ n in atTop, SitesInBlock (prop20SmallBottom n) (prop20Radius n) sites := by
  apply eventually_all.2
  intro i
  filter_upwards [eventually_prop20_smallRank_ge ((sites i).1 + 2),
    tendsto_prop20Radius.eventually_ge_atTop |(sites i).2|] with n hRank hTime
  exact ⟨by unfold prop20SmallBottom; omega, abs_le.mp hTime⟩

/-- Uniform control of the sampled small floor of Lemma 20.2, including
the prescribed bridge endpoint errors on the same exterior event. -/
def HasProp20SmallBoundaryControl (bad : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ (L : Ensemble), FitsProp20Boundary n L →
    ∀ hAcc : 0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L
      {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L Z},
    (prop20ExtendedBridgeLaw n L hAcc : Measure Ensemble).real (prop20BridgeGood n)ᶜ ≤ bad n

/-- The uniform error probabilities of the Airy exteriors in (20.24). -/
def HasProp20AirySandwichControl (S : Measure Ensemble) (badL badU : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop,
    (S.map (prop20MovedAiry true n)).real (prop20AirySandwichGood true n)ᶜ ≤ badL n ∧
    (S.map (prop20MovedAiry false n)).real (prop20AirySandwichGood false n)ᶜ ≤ badU n

/-- The finite bridge conditional law for the nested top ranks, restricted
to the only tests needed in Section 20.3. -/
def HasProp20NestedTopResampling : Prop :=
  ∀ᶠ n in atTop, ∀ (L : Ensemble),
    ∀ hAcc : 0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L
      {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L Z},
    let μ : Measure Ensemble := prop20ExtendedBridgeLaw n L hAcc
    let T := prop20Radius n
    let m := prop20SmallBottom n
    (∀ᵐ Z ∂μ, 0 < blockBridgeMeasure 1 (-T) T 0 m Z {p | AcceptsBlock (-T) T 0 m Z p}) ∧
    ∀ (k : ℕ) (sites : Fin k → ℕ × ℝ) (hW : SitesInBlock m T sites) (f : (Fin k → ℝ) →ᵇ ℝ),
      (∫ Z, f (finiteEval sites Z) ∂μ) = ∫ Z, topGibbsTest (pos_prop20Radius n) sites hW f Z ∂μ


theorem tendsto_prop20CurveScale (lower : Bool) :
    Tendsto (prop20CurveScale lower) atTop (𝓝 1) := by
  cases lower
  · simpa [prop20CurveScale] using! tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      tendsto_prop20CurvaturePerturbation
  · simpa [prop20CurveScale] using! tendsto_const_nhds (x := (1 : ℝ)) |>.add
      tendsto_prop20CurvaturePerturbation

theorem tendsto_prop20VerticalShift (lower : Bool) :
    Tendsto (prop20VerticalShift lower) atTop (𝓝 0) := by
  cases lower
  · simpa [prop20VerticalShift] using! tendsto_prop20SandwichShift
  · simpa [prop20VerticalShift] using! tendsto_prop20SandwichShift.neg

set_option maxHeartbeats 900000 in
/-- The good-boundary estimates and nested resampling give the two
ordered cylinder comparisons of Section 20.3. -/
theorem hasProp20CylinderSandwich_of_smallBoundary {S : Measure Ensemble}
    [IsProbabilityMeasure S] (hS : HasBrownianGibbs 1 S)
    {bad badL badU : ℕ → ℝ}
    (hBridge : HasProp20SmallBoundaryControl bad)
    (hAiry : HasProp20AirySandwichControl S badL badU)
    (hNested : HasProp20NestedTopResampling) :
    HasProp20CylinderSandwich S (prop20CurveScale true) (prop20CurveScale false)
      (prop20VerticalShift true) (prop20VerticalShift false)
      (fun n => badL n + bad n) (fun n => bad n + badU n) := by
  intro k sites
  filter_upwards [hBridge, hAiry, hNested, eventually_prop20_boundaries_ordered,
    eventually_sitesInProp20SmallBlock sites,
    (tendsto_prop20CurveScale true).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    (tendsto_prop20CurveScale false).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with n hB hA hN hOrder hw hqL hqU hW L hFit hAcc F hF hFm hFI
  let μ : Measure Ensemble := prop20ExtendedBridgeLaw n L hAcc
  let ν (lower : Bool) := S.map (prop20MovedAiry lower n)
  let E := prop20BridgeGood n
  let D (lower : Bool) := prop20AirySandwichGood lower n
  let T := prop20Radius n
  let m := prop20SmallBottom n
  let J := topGibbsTest (pos_prop20Radius n) sites hw F
  letI (lower : Bool) : IsProbabilityMeasure (ν lower) :=
    Measure.isProbabilityMeasure_map (measurable_prop20MovedAiry lower n).aemeasurable
  have hG (lower : Bool) : HasBrownianGibbs 1 (ν lower) := by
    have hp : 0 < prop20CurveScale lower n := by cases lower <;> assumption
    change HasBrownianGibbs 1 (S.map
      (affineShift 0 (prop20VerticalShift lower n) ∘ parabolicRescale (prop20CurveScale lower n)))
    rw [← Measure.map_map (measurable_affineShift _ _) (measurable_parabolicRescale _)]
    exact (hS.parabolic_rescale hp).add_affine _ _
  let f : (Fin k → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup F hF 1
    (fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hFI z).1] using (hFI z).2)
  have hId (lower : Bool) : (∫ Z, J Z ∂ν lower) =
      ∫ L', F (perturbedEvaluation sites (prop20CurveScale lower n) (prop20VerticalShift lower n) L') ∂S := by
    have hMeas : Measurable (fun Z => F (finiteEval sites Z)) :=
      hF.measurable.comp (measurable_finiteEval sites)
    have h := (integral_finiteEval_eq_topGibbs (hG lower) (pos_prop20Radius n) sites hw f).symm
    change (∫ Z, J Z ∂ν lower) = (∫ L', F (finiteEval sites L') ∂ν lower) at h
    rw [h, integral_map (measurable_prop20MovedAiry lower n).aemeasurable hMeas.aestronglyMeasurable]
    rfl
  have hZ : (∫ Z, J Z ∂μ) = ∫ Z, F (evalTopBlock (pos_prop20Radius n) sites hW Z)
      ∂(avoidanceBlockMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L) := by
    have h := ((hN L hAcc).2 k sites hw f).symm
    change (∫ Z, J Z ∂μ) = (∫ L', F (finiteEval sites L') ∂μ) at h
    rw [h]
    exact integral_extendedBridgeLaw_test n L hAcc sites hW hF
  have hE : MeasurableSet E := measurableSet_topProfileEvent _ _ _ _ _
  have hD (lower : Bool) : MeasurableSet (D lower) := measurableSet_topProfileEvent _ _ _ _ _
  have hp (lower : Bool) : ∀ᵐ Z ∂ν lower,
      0 < blockBridgeMeasure 1 (-T) T 0 m Z {p | AcceptsBlock (-T) T 0 m Z p} :=
    ((hG lower).2.2 (-T) T 0 m ((neg_lt_zero.mpr (pos_prop20Radius n)).trans (pos_prop20Radius n))).1
  have hlo := integral_topGibbsTest_le_of_exterior_order
    (pos_prop20Radius n) sites hw hF hFm hFI (hp true) (hN L hAcc).1 (hD true) hE
    (ae_of_all _ fun V => ae_of_all _ fun Z hV hZ' => hOrder.1 V hV Z hZ')
  have hhi := integral_topGibbsTest_le_of_exterior_order
    (pos_prop20Radius n) sites hw hF hFm hFI (hN L hAcc).1 (hp false) hE (hD false)
    (ae_of_all _ fun Z => ae_of_all _ fun V hZ' hV => hOrder.2 Z hZ' V hV)
  change (∫ Z, J Z ∂ν true) ≤ (∫ Z, J Z ∂μ) + (ν true).real (D true)ᶜ + μ.real Eᶜ at hlo
  change (∫ Z, J Z ∂μ) ≤ (∫ Z, J Z ∂ν false) + μ.real Eᶜ + (ν false).real (D false)ᶜ at hhi
  have hBound := hB L hFit hAcc
  simp only [hId, hZ] at hlo hhi
  exact ⟨by linarith only [hlo, hBound, hA.1], by linarith only [hhi, hBound, hA.2]⟩

/-- The remaining inputs from Lemma 20.2, Airy rigidity, and the nested
conditional bridge law suffice for Proposition 20.1. -/
theorem hasProp20BridgeLimit_of_smallBoundary
    {A : ProbabilityMeasure Ensemble} (hA : IsStationaryAiryLaw (A : Measure Ensemble))
    (hS : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {bad badL badU : ℕ → ℝ}
    (hBad : Tendsto bad atTop (𝓝 0)) (hBadL : Tendsto badL atTop (𝓝 0))
    (hBadU : Tendsto badU atTop (𝓝 0))
    (hBridge : HasProp20SmallBoundaryControl bad)
    (hAiry : HasProp20AirySandwichControl ((A : Measure Ensemble).map scaledParabolicAiry) badL badU)
    (hNested : HasProp20NestedTopResampling) :
    HasProp20BridgeLimit ((A : Measure Ensemble).map scaledParabolicAiry) := by
  letI : IsProbabilityMeasure ((A : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  apply hasProp20BridgeLimit_of_cylinderSandwich hA (tendsto_prop20CurveScale true)
    (tendsto_prop20CurveScale false) (tendsto_prop20VerticalShift true)
    (tendsto_prop20VerticalShift false) (by simpa only [add_zero] using hBadL.add hBad)
    (by simpa only [add_zero] using hBad.add hBadU)
  exact hasProp20CylinderSandwich_of_smallBoundary hS hBridge hAiry hNested

end

end AggarwalHuang
