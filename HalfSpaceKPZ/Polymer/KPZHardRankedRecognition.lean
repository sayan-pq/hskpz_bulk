module

public import HalfSpaceKPZ.Polymer.KPZHardRankedProbeLimit
public import HalfSpaceKPZ.Polymer.KPZHardLowerRecognition
public import HalfSpaceKPZ.Probability.RankedPrefixRecognition
import HalfSpaceKPZ.Polymer.KPZHardPointAtomless
import HalfSpaceKPZ.Probability.NormalizedKernelEvent
import HalfSpaceKPZ.Probability.LocalLIntegralReplacement
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Recognition of the next ranked path from disjoint bottom-dip probes -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private def compactRankedProbeEndpoints {m : ℕ} {T : ℝ≥0}
    (p : Fin (m+1) → C(Iic T,ℝ)) : BrownianBridgeEndpointPair (m+1) :=
  (fun i ↦ p i ⟨0,mem_Iic.mpr zero_le⟩,fun i ↦ p i ⟨T,le_rfl⟩)

private theorem measurable_compactRankedProbeEndpoints {m : ℕ} {T : ℝ≥0} :
    Measurable (compactRankedProbeEndpoints (m := m) (T := T)) := by
  refine (Measurable.of_eval fun i ↦ ?_).prodMk (Measurable.of_eval fun i ↦ ?_)
  · exact (ContinuousMap.measurable_eval (⟨0,mem_Iic.mpr zero_le⟩ : Iic T)).comp (measurable_pi_apply i)
  · exact (ContinuousMap.measurable_eval (⟨T,le_rfl⟩ : Iic T)).comp (measurable_pi_apply i)

private def compactNormalizedRankedDip (m : ℕ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (p : Fin (m+1) → C(Iic T,ℝ)) : ℝ≥0∞ :=
  (brownianCompactBottomDip m T r).indicator (fun _ ↦ 1) p /
    brownianMutualOrderCompactKernel m (√2) hT (compactRankedProbeEndpoints p)
      (brownianCompactBottomDip m T r)

private theorem measurable_compactNormalizedRankedDip (m : ℕ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ) :
    Measurable (compactNormalizedRankedDip m hT r) :=
  (measurable_const.indicator (measurableSet_brownianCompactBottomDip m T r)).div
    (((brownianMutualOrderCompactKernel m (√2) hT).measurable_coe
      (measurableSet_brownianCompactBottomDip m T r)).comp measurable_compactRankedProbeEndpoints)

/-- The normalized dip is observable from the top prefix alone. -/
def rankedPrefixNormalizedProbe (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (p : Fin (m+1) → C(ℝ,ℝ)) : ℝ≥0∞ :=
  compactNormalizedRankedDip m hT r (oySpatialWindow m a T p)

theorem measurable_rankedPrefixNormalizedProbe (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ) :
    Measurable (rankedPrefixNormalizedProbe m a hT r) :=
  (measurable_compactNormalizedRankedDip m hT r).comp (continuous_oySpatialWindow m a T).measurable

private def probeParametersOfExterior (m : ℕ) (a : ℝ) (T : ℝ≥0)
    (e : OYSpatialTopBlockExterior m a T) : BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ) :=
  oySpatialPrefixParameters m 0 a T (prefixProductProjection 1 e)

private theorem measurable_probeParametersOfExterior (m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (probeParametersOfExterior m a T) :=
  (continuous_oySpatialPrefixParameters m 0 a T).measurable.comp (measurable_prefixProductProjection 1)

private def rankedProbeParameters (m : ℕ) (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) :
    BrownianBridgeEndpointPair (m+1) × C(Iic T,ℝ) :=
  probeParametersOfExterior m a T (oySpatialTopBlockExterior m a T f)

private theorem compactRankedProbeEndpoints_observed (m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) :
    compactRankedProbeEndpoints (oySpatialTopBlockWindow m a T f) = (rankedProbeParameters m a T f).1 := by
  apply Prod.ext
  · funext i
    change f i.val (a+((0:ℝ≥0):ℝ)) = f i.val a
    rw [NNReal.coe_zero,add_zero]
  · rfl

private def expectedRankedNormalizedProbe (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (f : ℕ → C(ℝ,ℝ)) : ℝ≥0∞ :=
  brownianHardRankedProbeRatio m (√2) hT (rankedProbeParameters m a T f) r

private theorem measurable_expectedRankedNormalizedProbe (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ) :
    Measurable (expectedRankedNormalizedProbe m a hT r) := by
  let mP := (measurable_probeParametersOfExterior m a T).comp (measurable_oySpatialTopBlockExterior m a T)
  unfold expectedRankedNormalizedProbe brownianHardRankedProbeRatio
  exact (((brownianHardNearestLowerCompactKernel m (√2) hT).measurable_coe
    (measurableSet_brownianCompactBottomDip m T r)).comp mP).div
      (((brownianMutualOrderCompactKernel m (√2) hT).measurable_coe
        (measurableSet_brownianCompactBottomDip m T r)).comp mP.fst)

private theorem lintegral_expectedRankedNormalizedProbe {μ : Measure (ℕ → C(ℝ,ℝ))} [IsFiniteMeasure μ]
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (r : ℝ)
    (hGibbs : let E := oySpatialTopBlockExterior m a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.map E).compProd (kpzHardKernel m a hT))
    (W : OYSpatialTopBlockExterior m a T → ℝ≥0∞) (mW : Measurable W) :
    (∫⁻ f, W (oySpatialTopBlockExterior m a T f) * expectedRankedNormalizedProbe m a hT r f ∂μ) =
      ∫⁻ f, W (oySpatialTopBlockExterior m a T f) *
        rankedPrefixNormalizedProbe m a hT r (rankedPrefixProjection (m+1) f) ∂μ := by
  let E := oySpatialTopBlockExterior m a T
  let I := oySpatialTopBlockWindow m a T
  let R (e : OYSpatialTopBlockExterior m a T) :=
    brownianMutualOrderCompactKernel m (√2) hT (probeParametersOfExterior m a T e).1
      (brownianCompactBottomDip m T r)
  have mR : Measurable R := ((brownianMutualOrderCompactKernel m (√2) hT).measurable_coe
    (measurableSet_brownianCompactBottomDip m T r)).comp (measurable_probeParametersOfExterior m a T).fst
  have h := lintegral_normalizedKernelEvent (measurable_oySpatialTopBlockExterior m a T)
    (continuous_oySpatialTopBlockWindow m a T).measurable hGibbs
    (measurableSet_brownianCompactBottomDip m T r) mW mR
  convert h using 1
  · apply lintegral_congr
    intro f
    change W (E f) * (brownianHardNearestLowerCompactKernel m (√2) hT
      (rankedProbeParameters m a T f) (brownianCompactBottomDip m T r) / R (E f)) = _
    rw [kpzHardKernel_apply_eq_prefix m 0 a hT,kpzHardPrefixKernel_apply]
    rfl
  · apply lintegral_congr
    intro f
    change W (E f) * (compactNormalizedRankedDip m hT r (I f)) = _
    rw [compactNormalizedRankedDip,compactRankedProbeEndpoints_observed]
    rfl

private theorem expectedRankedNormalizedProbe_le_one (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (r : ℝ) (f : ℕ → C(ℝ,ℝ)) (hf : ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) :
    expectedRankedNormalizedProbe m a hT r f ≤ 1 := by
  apply brownianHardRankedProbeRatio_le_one m (by positivity) hT (rankedProbeParameters m a T f)
  · exact fun i j hij ↦ hf a hij
  · exact fun i j hij ↦ hf (a+(T:ℝ)) hij
  · change f (m+1) (a+((0:ℝ≥0):ℝ)) < f m a
    simp only [NNReal.coe_zero,add_zero]
    exact hf a (Nat.lt_succ_self _)
  · exact hf _ (Nat.lt_succ_self _)

private theorem tendsto_expectedRankedNormalizedProbe (m : ℕ) (a r : ℝ) (f : ℕ → C(ℝ,ℝ))
    (hf : ∀ x : ℝ, StrictAnti (fun i : ℕ ↦ f i x)) (ht : f m a ≠ r) (hl : f (m+1) a ≠ r) :
    Tendsto (fun n ↦ expectedRankedNormalizedProbe m a (probeWindowLength_pos n) r f) atTop
      (𝓝 (if f (m+1) a < r then 1 else 0)) := by
  let p (n) := rankedProbeParameters m a (probeWindowLength n) f
  have hT : Tendsto (fun n ↦ (probeWindowLength n:ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero,Function.comp_def] using
      NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_probeWindowLength
  have hNear : Tendsto (fun n ↦ a+(probeWindowLength n:ℝ)) atTop (𝓝 a) := by
    simpa only [add_zero] using hT.const_add a
  have hLocal (d : ℝ) (hd : 0 < d) :
      ∀ᶠ n in atTop, ∀ u : Iic (probeWindowLength n), |(p n).2 u-f (m+1) a| < d := by
    obtain ⟨ε,hε,hMod⟩ := Metric.tendsto_nhds_nhds.mp
      ((f (m+1)).continuous.continuousAt.tendsto) d hd
    filter_upwards [hT.eventually_lt_const hε] with n hn u
    have ht' : dist (a+(u.val:ℝ)) a < ε := by
      rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg u.val)]
      exact (show (u.val:ℝ) ≤ probeWindowLength n from u.property).trans_lt hn
    change |f (m+1) (a+(u.val:ℝ))-f (m+1) a| < d
    simpa only [Real.dist_eq] using hMod ht'
  apply tendsto_brownianHardRankedProbeRatio (by positivity : 0 < √2) probeWindowLength_pos
    tendsto_probeWindowLength p (z := fun i ↦ f i.val a)
  · exact fun i j hij ↦ hf a hij
  · exact fun _ ↦ tendsto_const_nhds
  · exact fun i ↦ (f i.val).continuous.continuousAt.tendsto.comp hNear
  · exact fun _ i j hij ↦ hf a hij
  · exact fun _ i j hij ↦ hf _ hij
  · intro n
    change f (m+1) (a+((0:ℝ≥0):ℝ)) < f m a
    simp only [NNReal.coe_zero,add_zero]
    exact hf a (Nat.lt_succ_self _)
  · exact fun _ ↦ hf _ (Nat.lt_succ_self _)
  · exact hf a (Nat.lt_succ_self _)
  · exact ht
  · exact hl
  · intro q hq
    filter_upwards [hLocal (q-f (m+1) a) (sub_pos.mpr hq)] with n hn u
    linarith [(abs_lt.mp (hn u)).2]
  · intro q hq
    filter_upwards [hLocal (f (m+1) a-q) (sub_pos.mpr hq)] with n hn u
    linarith [(abs_lt.mp (hn u)).1]

private theorem rankedRawProbe_visible {m : ℕ} {a b : ℝ} {T U : ℝ≥0} (hU : 0 < U) (r : ℝ)
    (h : ∀ u : Iic U, b+(u.val:ℝ) ∈ OYSpatialOutsideTime a T) :
    ∃ W : OYSpatialTopBlockExterior m a T → ℝ≥0∞, Measurable W ∧
      ∀ f, W (oySpatialTopBlockExterior m a T f) =
        rankedPrefixNormalizedProbe m b hU r (rankedPrefixProjection (m+1) f) := by
  let V (e : OYSpatialTopBlockExterior m a T) (i : Fin (m+1)) :=
    readDisjointSpatialWindow h (e.2 i)
  have mV : Measurable V := Measurable.of_eval fun i ↦
    (measurable_readDisjointSpatialWindow h).comp ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨compactNormalizedRankedDip m hU r ∘ V,
    (measurable_compactNormalizedRankedDip m hU r).comp mV, ?_⟩
  intro f
  rfl

private theorem rankedExpectedProbe_visible {m : ℕ} {a b : ℝ} {T U : ℝ≥0} (hU : 0 < U) (r : ℝ)
    (h : ∀ u : Iic U, b+(u.val:ℝ) ∈ OYSpatialOutsideTime a T) :
    ∃ W : OYSpatialTopBlockExterior m a T → ℝ≥0∞, Measurable W ∧
      ∀ f, W (oySpatialTopBlockExterior m a T f) = expectedRankedNormalizedProbe m b hU r f := by
  let V (e : OYSpatialTopBlockExterior m a T) (i : Fin (m+1)) :=
    readDisjointSpatialWindow h (e.2 i)
  have mV : Measurable V := Measurable.of_eval fun i ↦
    (measurable_readDisjointSpatialWindow h).comp ((measurable_pi_apply i).comp measurable_snd)
  let P (e : OYSpatialTopBlockExterior m a T) :=
    (compactRankedProbeEndpoints (V e),readDisjointSpatialWindow h (e.1 0).1)
  have mP : Measurable P :=
    (measurable_compactRankedProbeEndpoints.comp mV).prodMk
      ((measurable_readDisjointSpatialWindow h).comp ((measurable_pi_apply 0).comp measurable_fst).fst)
  let W (e : OYSpatialTopBlockExterior m a T) := brownianHardRankedProbeRatio m (√2) hU (P e) r
  have mW : Measurable W := by
    unfold W brownianHardRankedProbeRatio
    exact (((brownianHardNearestLowerCompactKernel m (√2) hU).measurable_coe
      (measurableSet_brownianCompactBottomDip m U r)).comp mP).div
        (((brownianMutualOrderCompactKernel m (√2) hU).measurable_coe
          (measurableSet_brownianCompactBottomDip m U r)).comp mP.fst)
  refine ⟨W,mW,fun f ↦ ?_⟩
  have hP : P (oySpatialTopBlockExterior m a T f) = rankedProbeParameters m b U f := by
    apply Prod.ext
    · exact compactRankedProbeEndpoints_observed m b U f
    · rfl
  exact congrArg (fun p ↦ brownianHardRankedProbeRatio m (√2) hU p r) hP

/-- A bounded finite-grid test of a top prefix, multiplied by disjoint normalized
bottom-dip probes, recovers its joint orthants with the next line. -/
theorem tendsto_rankedPrefixProbes_grid_nextLowerOrthant (m : ℕ)
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hOrdered : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : ∀ (k : ℕ) (s : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior k s T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow k s T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel k s hT))
    (S T : Finset ℝ) (B : Set (Fin (m+1) × S → ℝ)) (mB : MeasurableSet B) (r : T → ℝ) :
    Tendsto (fun n ↦ ∫⁻ p, B.indicator (fun _ ↦ (1:ℝ≥0∞)) (rankedPrefixGridEvaluation S p) *
        ∏ i : T, rankedPrefixNormalizedProbe m i.val (probeWindowLength_pos n) (r i) p
        ∂(μ.toMeasure.map (rankedPrefixProjection (m+1)))) atTop
      (𝓝 (∫⁻ f in {f : ℕ → C(ℝ,ℝ) | ∀ i : T, f (m+1) i.val < r i},
        B.indicator (fun _ ↦ (1:ℝ≥0∞)) (rankedPrefixGridEvaluation S (rankedPrefixProjection (m+1) f))
        ∂μ.toMeasure)) := by
  classical
  let Q := rankedPrefixProjection (A := C(ℝ,ℝ)) (m+1)
  let a (i : T) : ℝ := i.val
  let A := {f : ℕ → C(ℝ,ℝ) | ∀ i : T, f (m+1) (a i) < r i}
  let φ := B.indicator (fun _ ↦ (1:ℝ≥0∞))
  let w (f : ℕ → C(ℝ,ℝ)) := φ (rankedPrefixGridEvaluation S (Q f))
  let G (n : ℕ) (i : T) (f : ℕ → C(ℝ,ℝ)) :=
    expectedRankedNormalizedProbe m (a i) (probeWindowLength_pos n) (r i) f
  have mφ : Measurable φ := measurable_const.indicator mB
  have mw : Measurable w := mφ.comp ((measurable_rankedPrefixGridEvaluation S).comp
    (measurable_rankedPrefixProjection (m+1)))
  have hw (f) : w f ≤ 1 := by
    by_cases hf : rankedPrefixGridEvaluation S (Q f) ∈ B <;> simp [w,φ,hf]
  have mA : MeasurableSet A := by
    rw [show A = ⋂ i : T, {f : ℕ → C(ℝ,ℝ) | f (m+1) (a i) < r i} from by ext f; simp [A]]
    exact .iInter fun i ↦ measurableSet_lt ((ContinuousMap.measurable_eval (a i)).comp
      (measurable_pi_apply (m+1))) measurable_const
  have hOrder := ae_strictAnti_paths_of_kpzHardGibbs hOrdered hGibbs
  have hDom (n : ℕ) : (fun f ↦ w f * ∏ i : T, G n i f) ≤ᵐ[μ.toMeasure] fun _ ↦ 1 := by
    filter_upwards [hOrder] with f hf
    have h : (∏ i : T, G n i f) ≤ 1 := Finset.prod_le_one fun i _ ↦
      expectedRankedNormalizedProbe_le_one m (a i) (probeWindowLength_pos n) (r i) f hf
    exact (mul_le_mul' (hw _) h).trans_eq (mul_one 1)
  have hConv : ∀ᵐ f ∂μ.toMeasure,
      Tendsto (fun n ↦ w f * ∏ i : T, G n i f) atTop (𝓝 (A.indicator w f)) := by
    have hTop := ae_all_iff.mpr (fun i : T ↦ ae_kpzHardGibbs_eval_ne hGibbs m (a i) (r i))
    have hLower := ae_all_iff.mpr (fun i : T ↦ ae_kpzHardGibbs_eval_ne hGibbs (m+1) (a i) (r i))
    filter_upwards [hOrder,hTop,hLower] with f hf ht hl
    have h := ENNReal.tendsto_finsetProd_of_ne_top (f := fun i n ↦ G n i f)
      (a := fun i : T ↦ if f (m+1) (a i) < r i then 1 else 0) Finset.univ
      (fun i _ ↦ tendsto_expectedRankedNormalizedProbe m (a i) (r i) f hf (ht i) (hl i))
      (fun i _ ↦ by split <;> simp)
    convert ENNReal.Tendsto.const_mul (a := w f) h (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hw f))) using 1
    by_cases hA : f ∈ A
    · simp only [indicator_of_mem hA,ite_eq_left (hA _),Finset.prod_const_one,mul_one]
    · obtain ⟨i,hi⟩ := not_forall.mp hA
      rw [indicator_of_notMem hA,Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),mul_zero]
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ.toMeasure) (fun _ ↦ (1:ℝ≥0∞))
    (fun n ↦ mw.mul (Finset.measurable_prod _ fun i _ ↦ measurable_expectedRankedNormalizedProbe
      m (a i) (probeWindowLength_pos n) (r i))) hDom (by simp) hConv
  rw [lintegral_indicator mA] at h
  refine h.congr' ?_
  have hOut (i : T) (j : S) : ∀ᶠ n in atTop, j.val ∈ OYSpatialOutsideTime (a i) (probeWindowLength n) := by
    by_cases hb : j.val ≤ a i
    · exact Eventually.of_forall fun _ ↦ Or.inl hb
    · have ht : Tendsto (fun n ↦ (probeWindowLength n:ℝ)) atTop (𝓝 0) := by
        simpa only [NNReal.coe_zero,Function.comp_def] using
          NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_probeWindowLength
      have hA : Tendsto (fun n ↦ a i+(probeWindowLength n:ℝ)) atTop (𝓝 (a i)) := by
        simpa only [add_zero] using ht.const_add (a i)
      filter_upwards [hA.eventually_lt_const (lt_of_not_ge hb)] with n hn
      exact Or.inr hn.le
  have hBoth : ∀ᶠ n in atTop, ∀ (i : T) (j : S), j.val ∈ OYSpatialOutsideTime (a i) (probeWindowLength n) :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hOut i)
  filter_upwards [eventually_probeWindows_separated a Subtype.val_injective,hBoth] with n hn ho
  let d := probeWindowLength n
  let hd := probeWindowLength_pos n
  let E (i : T) := oySpatialTopBlockExterior m (a i) d
  let F (i : T) (f : ℕ → C(ℝ,ℝ)) := rankedPrefixNormalizedProbe m (a i) hd (r i) (Q f)
  have hAverage (i : T) (W : OYSpatialTopBlockExterior m (a i) d → ℝ≥0∞) (mW : Measurable W) :
      (∫⁻ f, W (E i f) * F i f ∂μ.toMeasure) = ∫⁻ f, W (E i f) * G n i f ∂μ.toMeasure :=
    (lintegral_expectedRankedNormalizedProbe m (a i) hd (r i) (hGibbs m (a i) d hd) W mW).symm
  have hW (i : T) : ∃ W : OYSpatialTopBlockExterior m (a i) d → ℝ≥0∞, Measurable W ∧
      ∀ f, W (E i f) = w f := by
    let W (p : OYSpatialTopBlockExterior m (a i) d) := φ (fun j : Fin (m+1) × S ↦ p.2 j.1 ⟨j.2.val,ho i j.2⟩)
    refine ⟨W,mφ.comp (Measurable.of_eval fun j ↦ ?_),fun f ↦ rfl⟩
    exact (ContinuousMap.measurable_eval (⟨j.2.val,ho i j.2⟩ : OYSpatialOutsideTime (a i) d)).comp
      ((measurable_pi_apply j.1).comp measurable_snd)
  have hReplace := lintegral_prod_eq_of_local_exterior (μ := μ.toMeasure) E F (G n) hAverage
    (fun i j hij ↦ rankedRawProbe_visible hd (r j) (hn i j hij))
    (fun i j hij ↦ rankedExpectedProbe_visible hd (r j) (hn i j hij)) w hW
  have mObs : Measurable (fun p : Fin (m+1) → C(ℝ,ℝ) ↦ φ (rankedPrefixGridEvaluation S p) *
      ∏ i : T, rankedPrefixNormalizedProbe m (a i) hd (r i) p) :=
    (mφ.comp (measurable_rankedPrefixGridEvaluation S)).mul
      (Finset.measurable_prod _ fun i _ ↦ measurable_rankedPrefixNormalizedProbe m (a i) hd (r i))
  rw [lintegral_map mObs (measurable_rankedPrefixProjection (m+1))]
  exact hReplace.symm

/-- A strictly ordered continuous hard Gibbs law is determined by the law
of its top curve. The proof uses only deterministic-window Gibbs identities. -/
theorem eq_of_topCurveLaw_of_kpzHardGibbs
    {μ ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hνOrder : ∀ x : ℝ, ∀ᵐ f ∂ν.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hμGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hνGibbs : ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      ν.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (ν.toMeasure.map E).compProd (kpzHardKernel m a hT))
    (hTop : μ.toMeasure.map (fun f ↦ f 0) = ν.toMeasure.map (fun f ↦ f 0)) : μ = ν := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_topLaw_of_rankedPrefixExtension hTop
  intro m hPrefix
  apply map_rankedPrefixAndNext_eq_of_grid_probeLimits (m+1) hPrefix
  intro S T B mB r
  refine ⟨fun n p ↦ B.indicator (fun _ ↦ (1:ℝ≥0∞)) (rankedPrefixGridEvaluation S p) *
    ∏ i : T, rankedPrefixNormalizedProbe m i.val (probeWindowLength_pos n) (r i) p, ?_, ?_⟩
  · exact tendsto_rankedPrefixProbes_grid_nextLowerOrthant m hμOrder hμGibbs S T B mB r
  · exact tendsto_rankedPrefixProbes_grid_nextLowerOrthant m hνOrder hνGibbs S T B mB r

end HalfSpaceKPZ.Polymer
