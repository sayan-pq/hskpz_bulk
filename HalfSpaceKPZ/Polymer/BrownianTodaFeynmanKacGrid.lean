module

public import HalfSpaceKPZ.Polymer.BrownianBridgeDeterminantGrid
public import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeGrid
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeWindowKernel
import Mathlib.MeasureTheory.Integral.Pi

/-! # Grid densities of positive-temperature Feynman–Kac bridges -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- The real-valued soft Toda weight of an entire bridge family. -/
@[expose] def brownianTodaRealWeight {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) (w : BrownianBridgeFamily (n+1)) : ℝ :=
  ∏ i : Fin n, bridgeSoftWeight T H (w i.succ) (w i.castSucc)

theorem brownianSoftBridgeChainWeight_eq_ofReal {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (w : BrownianBridgeFamily (n+1)) :
    brownianSoftBridgeChainWeight T H w = ENNReal.ofReal (brownianTodaRealWeight T H w) := by
  unfold brownianSoftBridgeChainWeight consecutiveGridProduct brownianSoftBridgeInteraction brownianTodaRealWeight
  rw [ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ ↦ (exp_pos _).le

theorem measurable_brownianTodaRealWeight {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (brownianTodaRealWeight (n := n) T H) := by
  unfold brownianTodaRealWeight
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have m : Measurable (fun w : BrownianBridgeFamily (n+1) ↦ (w i.succ,w i.castSucc)) :=
    (measurable_pi_apply i.succ).prodMk (measurable_pi_apply i.castSucc)
  exact (continuous_bridgeSoftWeight T H).measurable.comp m

theorem brownianTodaRealWeight_pos {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) (w : BrownianBridgeFamily (n+1)) :
    0 < brownianTodaRealWeight T H w :=
  Finset.prod_pos fun _ _ ↦ exp_pos _

private theorem brownianTodaRealWeight_le_one {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ q, 0 ≤ H q)
    (w : BrownianBridgeFamily (n+1)) : brownianTodaRealWeight T H w ≤ 1 := by
  unfold brownianTodaRealWeight
  exact Finset.prod_le_one₀ (fun _ _ ↦ (exp_pos _).le)
    (fun _ _ ↦ exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ hH _)))

/-- Pin all coordinates independently using unit-variance Brownian bridges. -/
@[expose] def brownianTodaPinnedPaths {n : ℕ} (T : ℝ≥0) (x y : Fin n → ℝ)
    (p : BrownianBridgeFamily n) : BrownianBridgeFamily n :=
  fun i ↦ brownianBridgePath T (x i) (y i) (p i)

theorem measurable_brownianTodaPinnedPaths {n : ℕ} (T : ℝ≥0) (x y : Fin n → ℝ) :
    Measurable (brownianTodaPinnedPaths T x y) :=
  Measurable.of_eval fun i ↦ (measurable_brownianBridgePath T (x i) (y i)).comp (measurable_pi_apply i)

/-- The Feynman–Kac bridge mass at fixed endpoints. -/
@[expose] def brownianTodaBridgeMass {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) (x y : Fin (n+1) → ℝ) : ℝ :=
  ∫ p, brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p)
    ∂(Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw)

theorem brownianTodaBridgeMass_pos {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ q, 0 ≤ H q)
    (x y : Fin (n+1) → ℝ) : 0 < brownianTodaBridgeMass T H x y := by
  let μ := Measure.pi (fun _ : Fin (n+1) ↦ brownianPathLaw)
  let f (p : BrownianBridgeFamily (n+1)) := brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p)
  have mf : Measurable f :=
    (measurable_brownianTodaRealWeight T H).comp (measurable_brownianTodaPinnedPaths T x y)
  have hf (p) : 0 < f p := brownianTodaRealWeight_pos T H _
  have hi : Integrable f μ := Integrable.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs,abs_of_pos (hf p)]
    exact brownianTodaRealWeight_le_one T H hH _)
  rw [brownianTodaBridgeMass,integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun p ↦ (hf p).le) hi]
  have hS : Function.support f = univ := by
    ext p
    exact ⟨fun _ ↦ mem_univ _,fun _ ↦ (hf p).ne'⟩
  rw [hS,measure_univ]
  exact zero_lt_one

/-- The Brownian Feynman–Kac transition density in the same physical
variance and rank order as the pinned bridge. -/
@[expose] def brownianTodaTransitionDensity {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (x y : Fin (n+1) → ℝ) : ℝ :=
  independentHeatDensity T x y * brownianTodaBridgeMass T H x y

theorem brownianTodaTransitionDensity_pos {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ))
    (hH : ∀ q, 0 ≤ H q) (x y : Fin (n+1) → ℝ) :
    0 < brownianTodaTransitionDensity T H x y :=
  mul_pos (Finset.prod_pos fun _ _ ↦ heatKernel_pos hT.ne' _) (brownianTodaBridgeMass_pos T H hH x y)

private theorem intervalIntegral_fin_sum {m : ℕ} (f : ℝ → ℝ) (τ : Fin (m+1) → ℝ)
    (hf : Continuous f) :
    (∑ j : Fin m, ∫ u in τ j.castSucc..τ j.succ, f u) =
      ∫ u in τ 0..τ (Fin.last m), f u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ,Fin.succ_last]
    rw [ih (fun i ↦ τ i.castSucc),Fin.castSucc_zero]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private def todaTranslatedPath (s : ℝ≥0) (w : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  w.comp ⟨fun u ↦ s+u,continuous_const.add continuous_id⟩

private theorem bridgeSoftWeight_grid_mul {m : ℕ} (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ)
    {T : ℝ≥0} (hZero : τ 0 = 0) (hLast : τ (Fin.last m) = T)
    (H : C(ℝ,ℝ)) (lower upper : C(ℝ≥0,ℝ)) :
    bridgeSoftWeight T H lower upper = ∏ j : Fin m,
      bridgeSoftWeight (τ j.succ-τ j.castSucc) H
        (todaTranslatedPath (τ j.castSucc) lower) (todaTranslatedPath (τ j.castSucc) upper) := by
  let f (u : ℝ) := H (lower u.toNNReal-upper u.toNNReal)
  have cf : Continuous f := H.continuous.comp ((lower.continuous.comp continuous_real_toNNReal).sub
    (upper.continuous.comp continuous_real_toNNReal))
  have hI (j : Fin m) :
      (∫ u in Icc (0:ℝ) ((τ j.succ-τ j.castSucc : ℝ≥0):ℝ),
        H (todaTranslatedPath (τ j.castSucc) lower u.toNNReal-
          todaTranslatedPath (τ j.castSucc) upper u.toNNReal)) =
        ∫ u in (τ j.castSucc:ℝ)..(τ j.succ:ℝ), f u := by
    let a := τ j.castSucc
    let b := τ j.succ
    have hab : a ≤ b := hτ.monotone (Fin.castSucc_le_succ j)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity)]
    have hTrans : (∫ u in (0:ℝ)..((b-a:ℝ≥0):ℝ), f (u+(a:ℝ))) =
        ∫ u in (a:ℝ)..(b:ℝ), f u := by
      rw [intervalIntegral.integral_comp_add_right,zero_add,NNReal.coe_sub hab,sub_add_cancel]
    rw [← hTrans]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by positivity)] at hu
    have he : a+u.toNNReal = (u+(a:ℝ)).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add,Real.coe_toNNReal _ hu.1]
      exact (add_comm (a:ℝ) u).trans (Real.coe_toNNReal _ (add_nonneg hu.1 a.property)).symm
    change H (lower (a+u.toNNReal)-upper (a+u.toNNReal)) = H (lower _-upper _)
    rw [he]
  have hFull : (∫ u in (0:ℝ)..(T:ℝ), f u) =
      ∑ j : Fin m, ∫ u in (τ j.castSucc:ℝ)..(τ j.succ:ℝ), f u := by
    rw [intervalIntegral_fin_sum f (fun j ↦ (τ j:ℝ)) cf,hZero,hLast,NNReal.coe_zero]
  simp only [bridgeSoftWeight,hI,← exp_sum]
  rw [Finset.sum_neg_distrib,← hFull]
  congr 2
  exact (integral_Icc_eq_integral_Ioc).trans (intervalIntegral.integral_of_le T.property).symm


private theorem brownianTodaRealWeight_eq_of_eqOn {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (w v : BrownianBridgeFamily (n+1)) (h : ∀ i, EqOn (w i) (v i) (Iic T)) :
    brownianTodaRealWeight T H w = brownianTodaRealWeight T H v := by
  apply Finset.prod_congr rfl
  intro j _
  unfold bridgeSoftWeight
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  have hu' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
  change H (w j.succ u.toNNReal-w j.castSucc u.toNNReal) =
    H (v j.succ u.toNNReal-v j.castSucc u.toNNReal)
  rw [h j.succ hu',h j.castSucc hu']

private theorem brownianTodaRealWeight_factor_segments {m n : ℕ} (τ : Fin (m+1) → ℝ≥0)
    (hτ : StrictMono τ) {T : ℝ≥0} (hZero : τ 0 = 0) (hLast : τ (Fin.last m) = T)
    (H : C(ℝ,ℝ)) (x y : Fin (n+1) → ℝ) (p : BrownianBridgeFamily (n+1)) :
    brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p) =
      ∏ j : Fin m, brownianTodaRealWeight (τ j.succ-τ j.castSucc) H
        (segmentAtKnots τ j (gridBridgeKnots τ T x y p,gridBridgeResiduals τ p j)) := by
  let W := brownianTodaPinnedPaths T x y p
  let d (j : Fin m) := τ j.succ-τ j.castSucc
  let V (j : Fin m) (i : Fin (n+1)) := todaTranslatedPath (τ j.castSucc) (W i)
  calc
    _ = ∏ j : Fin m, brownianTodaRealWeight (d j) H (V j) := by
      unfold brownianTodaRealWeight
      conv_lhs =>
        arg 2
        intro i
        rw [bridgeSoftWeight_grid_mul τ hτ hZero hLast H]
      exact Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      apply brownianTodaRealWeight_eq_of_eqOn
      intro i u hu
      change brownianBridgePath T (x i) (y i) (p i) (τ j.castSucc+u) =
        gridCenteredBrownianSegment τ j (p i) u+
          brownianBridgePath T (x i) (y i) (p i) (τ j.castSucc)+
          (u:ℝ)/((τ j.succ-τ j.castSucc : ℝ≥0):ℝ) *
            (brownianBridgePath T (x i) (y i) (p i) (τ j.succ)-
              brownianBridgePath T (x i) (y i) (p i) (τ j.castSucc))
      exact brownianBridgePath_eq_gridCenteredBrownianSegment_add_affine τ hτ j T _ _ _ hu

private theorem integral_brownianTodaRealWeight_centered_segment {m n : ℕ} (τ : Fin (m+1) → ℝ≥0)
    (j : Fin m) (H : C(ℝ,ℝ)) (z : BrownianGridKnots (n+1) m) :
    let d := τ j.succ-τ j.castSucc
    let ν := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw.map (continuousCenteredBrownianBridge d)
    (∫ p, brownianTodaRealWeight d H (segmentAtKnots τ j (z,p)) ∂ν) =
      brownianTodaBridgeMass d H (fun i ↦ z i j.castSucc) (fun i ↦ z i j.succ) := by
  let d := τ j.succ-τ j.castSucc
  let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
  let C (p : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) := continuousCenteredBrownianBridge d (p i)
  have mC : Measurable C := Measurable.of_eval fun i ↦
    (measurable_continuousCenteredBrownianBridge d).comp (measurable_pi_apply i)
  have mW : Measurable (fun p ↦ brownianTodaRealWeight d H (segmentAtKnots τ j (z,p))) :=
    (measurable_brownianTodaRealWeight d H).comp ((measurable_segmentAtKnots τ j).comp measurable_prodMk_left)
  have hC : μ.map C = Measure.pi fun _ : Fin (n+1) ↦
      brownianPathLaw.map (continuousCenteredBrownianBridge d) :=
    Measure.pi_map_pi fun _ ↦ (measurable_continuousCenteredBrownianBridge d).aemeasurable
  change (∫ p, brownianTodaRealWeight d H (segmentAtKnots τ j (z,p)) ∂(_)) = _
  rw [← hC,integral_map mC.aemeasurable mW.aestronglyMeasurable]
  apply integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  apply brownianTodaRealWeight_eq_of_eqOn
  intro i u hu
  have hu' : u ≤ d := hu
  simp only [segmentAtKnots,C,brownianTodaPinnedPaths,continuousCenteredBrownianBridge,brownianBridgePath,
    ContinuousMap.coe_mk,bridge,centeredBridge,min_eq_left hu']
  unfold d
  ring

/-- Integrating the independent centered pieces conditional on the
knots gives the product of the interval Feynman–Kac bridge masses. -/
theorem map_brownianToda_weighted_knots {m n : ℕ} (τ : Fin (m+1) → ℝ≥0) (hτ : StrictMono τ)
    {T : ℝ≥0} (hZero : τ 0 = 0) (hLast : τ (Fin.last m) = T) (H : C(ℝ,ℝ)) (hH : ∀ q, 0 ≤ H q)
    (x y : Fin (n+1) → ℝ) :
    ((Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw).withDensity
      (fun p ↦ ENNReal.ofReal (brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p)))).map
        (gridBridgeKnots τ T x y) =
      ((Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw).map (gridBridgeKnots τ T x y)).withDensity
        (fun z ↦ ENNReal.ofReal (∏ j : Fin m, brownianTodaBridgeMass (τ j.succ-τ j.castSucc) H
          (fun i ↦ z i j.castSucc) (fun i ↦ z i j.succ))) := by
  let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
  let V := gridBridgeKnots τ T x y
  let C := gridBridgeResiduals (n := n+1) τ
  let d (j : Fin m) := τ j.succ-τ j.castSucc
  let ν (j : Fin m) := Measure.pi fun _ : Fin (n+1) ↦
    brownianPathLaw.map (continuousCenteredBrownianBridge (d j))
  let U := BrownianGridKnots (n+1) m × (Fin m → BrownianBridgeFamily (n+1))
  let f (z : BrownianGridKnots (n+1) m) (j : Fin m) (p : BrownianBridgeFamily (n+1)) :=
    brownianTodaRealWeight (d j) H (segmentAtKnots τ j (z,p))
  let B (p : U) := ∏ j : Fin m, f p.1 j (p.2 j)
  have mV : Measurable V := measurable_gridBridgeKnots τ T x y
  have mC : Measurable C := measurable_gridBridgeResiduals τ
  have hν (j : Fin m) : IsProbabilityMeasure (ν j) := by
    have : IsProbabilityMeasure (brownianPathLaw.map (continuousCenteredBrownianBridge (d j))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_continuousCenteredBrownianBridge _).aemeasurable).2 inferInstance
    unfold ν
    infer_instance
  have mB : Measurable B := Finset.measurable_prod _ fun j _ ↦
    (measurable_brownianTodaRealWeight (d j) H).comp ((measurable_segmentAtKnots τ j).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have mF (z : BrownianGridKnots (n+1) m) (j : Fin m) : Measurable (f z j) :=
    (measurable_brownianTodaRealWeight (d j) H).comp ((measurable_segmentAtKnots τ j).comp measurable_prodMk_left)
  have hF (z : BrownianGridKnots (n+1) m) (j : Fin m) (p : BrownianBridgeFamily (n+1)) :
      f z j p ∈ Ioc 0 1 :=
    ⟨brownianTodaRealWeight_pos _ _ _,brownianTodaRealWeight_le_one _ _ hH _⟩
  have hMap : μ.map (fun p ↦ (V p,C p)) = (μ.map V).prod (Measure.pi ν) :=
    map_brownianBridgeFamilyGrid_knots_and_centeredSegments τ hτ hLast x y
  have hW : (fun p ↦ ENNReal.ofReal (brownianTodaRealWeight T H (brownianTodaPinnedPaths T x y p))) =
      fun p ↦ ENNReal.ofReal (B (V p,C p)) :=
    funext fun p ↦ congrArg ENNReal.ofReal (brownianTodaRealWeight_factor_segments τ hτ hZero hLast H x y p)
  have hMass (z : BrownianGridKnots (n+1) m) :
      ∫⁻ p, ENNReal.ofReal (B (z,p)) ∂Measure.pi ν =
        ENNReal.ofReal (∏ j : Fin m, brownianTodaBridgeMass (d j) H
          (fun i ↦ z i j.castSucc) (fun i ↦ z i j.succ)) := by
    have iF (j : Fin m) : Integrable (f z j) (ν j) := Integrable.of_bound (mF z j).aestronglyMeasurable
      1 (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs,abs_of_pos (hF z j p).1]; exact (hF z j p).2)
    have hPos : ∀ p, 0 ≤ B (z,p) := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (hF _ _ _).1.le
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep iF) (ae_of_all _ hPos)]
    rw [integral_fintype_prod_eq_prod]
    simp only [f,ν,d,integral_brownianTodaRealWeight_centered_segment]
  change (μ.withDensity _).map V = (μ.map V).withDensity _
  rw [hW]
  ext S mS
  rw [Measure.map_apply mV mS,withDensity_apply _ (mV mS),withDensity_apply _ mS]
  have hRestrict : (μ.restrict (V ⁻¹' S)).map (fun p ↦ (V p,C p)) =
      ((μ.map V).restrict S).prod (Measure.pi ν) := by
    change (μ.restrict ((fun p ↦ (V p,C p)) ⁻¹' (Prod.fst ⁻¹' S))).map (fun p ↦ (V p,C p)) = _
    rw [← Measure.restrict_map (mV.prodMk mC) (mS.preimage measurable_fst),hMap,
      show Prod.fst ⁻¹' S = S ×ˢ univ from Set.ext fun p ↦ by simp,
      ← Measure.restrict_prod_eq_prod_univ]
  rw [← lintegral_map mB.ennreal_ofReal (mV.prodMk mC),hRestrict,lintegral_prod _
    mB.ennreal_ofReal.aemeasurable]
  simp only [hMass,d]


theorem measurable_brownianTodaBridgeMass {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) :
    Measurable (fun p : BrownianBridgeEndpointPair (n+1) ↦ brownianTodaBridgeMass T H p.1 p.2) := by
  let D (p : BrownianBridgeEndpointPair (n+1) × BrownianBridgeFamily (n+1)) :=
    brownianTodaPinnedPaths T p.1.1 p.1.2 p.2
  have mD : Measurable D := by
    apply Measurable.of_eval
    intro i
    have hc : Continuous (fun p : BrownianBridgeEndpointPair (n+1) × BrownianBridgeFamily (n+1) ↦
        ((⟨T,hT⟩ : {s : ℝ≥0 // 0 < s}),p.1.1 i,p.1.2 i,p.2 i)) :=
      continuous_const.prodMk (((continuous_apply i).comp continuous_fst.fst).prodMk
        (((continuous_apply i).comp continuous_fst.snd).prodMk ((continuous_apply i).comp continuous_snd)))
    exact (continuous_brownianBridgePath_positive.comp hc).measurable
  exact ((measurable_brownianTodaRealWeight T H).comp mD).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_brownianTodaTransitionDensity {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (H : C(ℝ,ℝ)) :
    Measurable (fun p : BrownianBridgeEndpointPair (n+1) ↦ brownianTodaTransitionDensity T H p.1 p.2) := by
  have mD : Measurable (fun p : BrownianBridgeEndpointPair (n+1) ↦ independentHeatDensity T p.1 p.2) := by
    unfold independentHeatDensity
    simp_rw [heatKernel_apply]
    fun_prop
  exact mD.mul (measurable_brownianTodaBridgeMass hT H)

/-- The Feynman–Kac bridge grid density, expressed in ordered time
coordinates with each complete state at one grid observation. -/
@[expose] def brownianTodaBridgeGridDensity {k n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (τ : Fin k → ℝ≥0) (x y : Fin (n+1) → ℝ)
    (z : Fin k → Fin (n+1) → ℝ) : ℝ :=
  let t := augmentBridgeGrid 0 T τ
  let q := augmentBridgeGrid x y z
  (∏ j : Fin (k+1), brownianTodaTransitionDensity (t j.succ-t j.castSucc) H (q j.castSucc) (q j.succ)) /
    brownianTodaTransitionDensity T H x y

private theorem map_withDensity_through_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    {F : X → Y} (mF : Measurable F) {G : Y → ℝ≥0∞} (mG : Measurable G) :
    (μ.withDensity (G ∘ F)).map F = (μ.map F).withDensity G := by
  ext S mS
  rw [Measure.map_apply mF mS,withDensity_apply _ (mF mS),withDensity_apply _ mS,
    Measure.restrict_map mF mS,lintegral_map mG mF]
  rfl

set_option maxHeartbeats 1600000 in
private theorem map_brownianTodaInteriorGrid_weighted_lineMajor {k n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ q, 0 ≤ H q) (τ : Fin k → ℝ≥0)
    (hτ : StrictMono τ) (hBetween : ∀ j, τ j ∈ Ioo 0 T) (x y : Fin (n+1) → ℝ) :
    let G (p : BrownianBridgeFamily (n+1)) := fun i j ↦ p i (τ j)
    (brownianSoftBridgeWindowLaw T H 1 x y).map G =
      volume.withDensity (fun z ↦ ENNReal.ofReal
        (brownianTodaBridgeGridDensity T H τ x y (fun j i ↦ z i j))) := by
  let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
  let B := brownianTodaPinnedPaths T x y
  let G (p : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) (j : Fin k) := p i (τ j)
  let t := augmentBridgeGrid 0 T τ
  let V := gridBridgeKnots t T x y
  let I (z : Fin (n+1) → Fin k → ℝ) (i : Fin (n+1)) := augmentBridgeGrid (x i) (y i) (z i)
  let R (z : BrownianGridKnots (n+1) (k+1)) (i : Fin (n+1)) (j : Fin k) := z i j.castSucc.succ
  let d (j : Fin (k+1)) := t j.succ-t j.castSucc
  let w (z : BrownianGridKnots (n+1) (k+1)) := ENNReal.ofReal (∏ j : Fin (k+1),
    brownianTodaBridgeMass (d j) H (fun i ↦ z i j.castSucc) (fun i ↦ z i j.succ))
  let W (p : BrownianBridgeFamily (n+1)) := ENNReal.ofReal (brownianTodaRealWeight T H p)
  have ht := strictMono_augmentBridgeGrid hT τ hτ hBetween
  have md (j : Fin (k+1)) : 0 < d j := tsub_pos_of_lt (ht Fin.castSucc_lt_succ)
  have mw : Measurable w := by
    apply Measurable.ennreal_ofReal
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    have mL : Measurable (fun z : BrownianGridKnots (n+1) (k+1) ↦ fun i ↦ z i j.castSucc) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply j.castSucc).comp (measurable_pi_apply i)
    have mU : Measurable (fun z : BrownianGridKnots (n+1) (k+1) ↦ fun i ↦ z i j.succ) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply j.succ).comp (measurable_pi_apply i)
    exact (measurable_brownianTodaBridgeMass (md j) H).comp (mL.prodMk mU)
  have mB := measurable_brownianTodaPinnedPaths T x y
  have mG : Measurable G := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval (τ j)).comp (measurable_pi_apply i)
  have mV : Measurable V := measurable_gridBridgeKnots t T x y
  have mI : Measurable I := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact measurable_const
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa only [I,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last] using measurable_const (a := y i)
      · simp only [I,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  have mR : Measurable R := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply j.castSucc.succ).comp (measurable_pi_apply i)
  have hR (z : Fin (n+1) → Fin k → ℝ) : R (I z) = z := by
    funext i j
    exact augmentBridgeGrid_interior _ _ _ _
  have hRec : R ∘ V = G ∘ B := by
    funext p i j
    simp [R,V,t,G,B,gridBridgeKnots,brownianTodaPinnedPaths,augmentBridgeGrid_interior]
  have hOrigin : ∀ᵐ p ∂μ, ∀ i, p i 0 = 0 := by
    classical
    apply ae_all_iff.mpr
    intro i
    have h := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have hm : μ.map (fun p ↦ p i) = brownianPathLaw := by rw [Measure.pi_map_eval]; simp
    rw [← hm] at h
    exact (Measure.tendsto_ae_map (measurable_pi_apply i).aemeasurable).eventually h
  have hI : V =ᵐ[μ] I ∘ (G ∘ B) := by
    filter_upwards [hOrigin] with p hp
    funext i j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [V,I,t,gridBridgeKnots,augmentBridgeGrid,brownianBridgePath,bridge,centeredBridge,hp i]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · have hEnd : brownianBridgePath T (x i) (y i) (p i) T = y i := bridge_at_duration hT.ne' _ _ _
        simpa only [V,I,t,gridBridgeKnots,Function.comp_apply,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last] using hEnd
      · simp [V,I,G,B,t,gridBridgeKnots,brownianTodaPinnedPaths,Function.comp_apply,augmentBridgeGrid]
  have hWeighted : (μ.withDensity (W ∘ B)).map V = (μ.map V).withDensity w :=
    map_brownianToda_weighted_knots t ht (augmentBridgeGrid_zero _ _ _) (augmentBridgeGrid_last _ _ _) H hH x y
  let D (z : Fin (n+1) → Fin k → ℝ) := ENNReal.ofReal (bridgeGridProductDensity T τ x y z)
  have hFree : μ.map (G ∘ B) = volume.withDensity D :=
    map_brownianBridgeFamily_interiorGrid_eq_withDensity hT τ hτ hBetween x y
  have mD : Measurable D := by
    unfold D bridgeGridProductDensity independentHeatDensity augmentBridgeGrid
    simp_rw [heatKernel_apply]
    fun_prop
  have hMid : (μ.withDensity (W ∘ B)).map (G ∘ B) = volume.withDensity (fun z ↦ D z*w (I z)) := by
    rw [← hRec,← Measure.map_map mR mV,hWeighted,Measure.map_congr hI,← Measure.map_map mI (mG.comp mB),
      map_weighted_insert_recover _ mI mR hR mw,hFree,← withDensity_mul _ mD (mw.comp mI)]
    rfl
  have hP : (Measure.pi fun i ↦ scaledBrownianBridgeReferenceMeasure 1 T (x i) (y i)) = μ.map B := by
    rw [show μ.map B = _ from Measure.pi_map_pi fun i ↦
      (measurable_brownianBridgePath T (x i) (y i)).aemeasurable]
    have hs (i : Fin (n+1)) : scaledBrownianBridgePath 1 T (x i) (y i) =
        brownianBridgePath T (x i) (y i) := by
      funext p
      unfold scaledBrownianBridgePath
      simp
    simp only [scaledBrownianBridgeReferenceMeasure,hs]
  have mW : Measurable W := (measurable_brownianTodaRealWeight T H).ennreal_ofReal
  let M := (μ.map B).withDensity W
  have hM : M = (μ.withDensity (W ∘ B)).map B := (map_withDensity_through_measurable μ mB mW).symm
  have hMass : M univ = ENNReal.ofReal (brownianTodaBridgeMass T H x y) := by
    rw [hM,Measure.map_apply mB MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hi : Integrable (fun p ↦ brownianTodaRealWeight T H (B p)) μ :=
      Integrable.of_bound ((measurable_brownianTodaRealWeight T H).comp mB).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs,abs_of_pos (brownianTodaRealWeight_pos T H _)]
          exact brownianTodaRealWeight_le_one T H hH _)
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun p ↦ (brownianTodaRealWeight_pos T H (B p)).le)).symm
  have hMMap : M.map G = volume.withDensity (fun z ↦ D z*w (I z)) := by
    rw [hM,Measure.map_map mG mB,hMid]
  change (brownianSoftBridgeWindowLaw T H 1 x y).map G = _
  unfold brownianSoftBridgeWindowLaw
  rw [hP,show brownianSoftBridgeChainWeight T H = W from
    funext (brownianSoftBridgeChainWeight_eq_ofReal T H)]
  change ((M univ)⁻¹ • M).map G = _
  have mDW : Measurable (fun z ↦ D z*w (I z)) := mD.mul (mw.comp mI)
  rw [Measure.map_smul _ mG.aemeasurable,hMMap,hMass,← withDensity_smul _ mDW]
  congr 1
  funext z
  have hp := brownianTodaBridgeMass_pos T H hH x y
  have hh : 0 < independentHeatDensity T x y := Finset.prod_pos fun _ _ ↦ heatKernel_pos hT.ne' _
  let q (j : Fin (k+2)) (i : Fin (n+1)) := I z i j
  let A := ∏ j : Fin (k+1), independentHeatDensity (d j) (q j.castSucc) (q j.succ)
  let C := ∏ j : Fin (k+1), brownianTodaBridgeMass (d j) H (q j.castSucc) (q j.succ)
  let Z := brownianTodaBridgeMass T H x y
  let P := independentHeatDensity T x y
  have hA : 0 ≤ A := Finset.prod_nonneg fun j _ ↦
    (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)
  have hQ (j : Fin (k+2)) : q j = augmentBridgeGrid x y (fun j i ↦ z i j) j := by
    funext i
    symm
    exact congrFun (show (fun j ↦ (augmentBridgeGrid x y (fun j i ↦ z i j) j) i) =
      augmentBridgeGrid (x i) (y i) (z i) from by
        funext j
        refine Fin.cases rfl (fun j ↦ ?_) j
        refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [augmentBridgeGrid]) j
  change (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal (A/P)*ENNReal.ofReal C) = _
  rw [← ENNReal.ofReal_inv_of_pos hp,← ENNReal.ofReal_mul (div_nonneg hA hh.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  apply congrArg ENNReal.ofReal
  unfold brownianTodaBridgeGridDensity brownianTodaTransitionDensity
  simp only [Finset.prod_mul_distrib, ← hQ]
  change Z⁻¹*(A/P*C) = (A*C)/(P*Z)
  ring


/-- The normalized soft Toda bridge has the consecutive Feynman–Kac
product density divided by the transition density of the whole interval. -/
theorem map_brownianSoftBridgeWindowLaw_grid_eq_toda {k n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (hH : ∀ q, 0 ≤ H q) (τ : Fin k → ℝ≥0)
    (hτ : StrictMono τ) (hBetween : ∀ j, τ j ∈ Ioo 0 T) (x y : Fin (n+1) → ℝ) :
    (brownianSoftBridgeWindowLaw T H 1 x y).map (fun (p : BrownianBridgeFamily (n+1)) j i ↦ p i (τ j)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (brownianTodaBridgeGridDensity T H τ x y z)) := by
  let A := Fin (n+1) → Fin k → ℝ
  let Z := Fin k → Fin (n+1) → ℝ
  let E : A ≃ᵐ Z :=
    { toFun := fun w j i ↦ w i j
      invFun := fun w i j ↦ w j i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_pi_apply i).comp (measurable_pi_apply j) }
  have hE : MeasurePreserving E volume volume := by
    refine ⟨E.measurable,?_⟩
    change (volume : Measure (Fin (n+1) → Fin k → ℝ)).map (fun w j i ↦ w i j) =
      (volume : Measure (Fin k → Fin (n+1) → ℝ))
    rw [volume_pi,(show (volume : Measure (Fin k → Fin (n+1) → ℝ)) =
      Measure.pi (fun _ : Fin k ↦ volume) from volume_pi)]
    simp_rw [volume_pi]
    exact map_finPi_transpose (fun _ : Fin (n+1) ↦ fun _ : Fin k ↦ (volume : Measure ℝ))
  let F (p : BrownianBridgeFamily (n+1)) : A := fun i j ↦ p i (τ j)
  have mF : Measurable F := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval (τ j)).comp (measurable_pi_apply i)
  let D (z : A) := ENNReal.ofReal (brownianTodaBridgeGridDensity T H τ x y (E z))
  have hTransport : ((volume : Measure A).withDensity D).map E =
      (volume : Measure Z).withDensity (D ∘ E.symm) := by
    ext S mS
    rw [Measure.map_apply E.measurable mS,withDensity_apply _ (E.measurable mS),
      withDensity_apply _ mS,← hE.map_eq,Measure.restrict_map E.measurable mS,
      lintegral_map_equiv (D ∘ E.symm) E]
    apply lintegral_congr
    intro z
    simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  change (brownianSoftBridgeWindowLaw T H 1 x y).map (E ∘ F) = _
  rw [← Measure.map_map E.measurable mF]
  have hF := map_brownianTodaInteriorGrid_weighted_lineMajor hT H hH τ hτ hBetween x y
  change (brownianSoftBridgeWindowLaw T H 1 x y).map F = volume.withDensity D at hF
  have hFunctor : D ∘ E.symm = fun z ↦ ENNReal.ofReal (brownianTodaBridgeGridDensity T H τ x y z) := by
    funext z
    change ENNReal.ofReal (brownianTodaBridgeGridDensity T H τ x y (E (E.symm z))) = _
    simp only [E.apply_symm_apply]
  rw [hF,hTransport,hFunctor]


/-- The soft bridge law has the given endpoint vectors almost surely. -/
theorem brownianSoftBridgeWindowLaw_unit_pinned_ae {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (H : C(ℝ,ℝ)) (x y : Fin (n+1) → ℝ) :
    ∀ᵐ p ∂brownianSoftBridgeWindowLaw T H 1 x y, (∀ i, p i 0 = x i) ∧ (∀ i, p i T = y i) := by
  let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
  let B := brownianTodaPinnedPaths T x y
  have mB := measurable_brownianTodaPinnedPaths T x y
  have hP : (Measure.pi fun i ↦ scaledBrownianBridgeReferenceMeasure 1 T (x i) (y i)) = μ.map B := by
    rw [show μ.map B = _ from Measure.pi_map_pi fun i ↦
      (measurable_brownianBridgePath T (x i) (y i)).aemeasurable]
    have hs (i : Fin (n+1)) : scaledBrownianBridgePath 1 T (x i) (y i) =
        brownianBridgePath T (x i) (y i) := by
      funext p
      unfold scaledBrownianBridgePath
      simp
    simp only [scaledBrownianBridgeReferenceMeasure,hs]
  have hOrigin : ∀ᵐ p ∂μ, ∀ i, p i 0 = 0 := by
    classical
    apply ae_all_iff.mpr
    intro i
    have h := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have hm : μ.map (fun p ↦ p i) = brownianPathLaw := by rw [Measure.pi_map_eval]; simp
    rw [← hm] at h
    exact (Measure.tendsto_ae_map (measurable_pi_apply i).aemeasurable).eventually h
  have hRaw : ∀ᵐ p ∂μ.map B, (∀ i, p i 0 = x i) ∧ (∀ i, p i T = y i) := by
    have mEval (i : Fin (n+1)) (t : ℝ≥0) : Measurable (fun p : BrownianBridgeFamily (n+1) ↦ p i t) :=
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
    have mS : MeasurableSet {p : BrownianBridgeFamily (n+1) | (∀ i, p i 0 = x i) ∧ (∀ i, p i T = y i)} := by
      simp only [Set.ofPred_and,Set.ofPred_forall]
      exact (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (mEval i 0) measurable_const).inter
        (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (mEval i T) measurable_const)
    apply (ae_map_iff mB.aemeasurable mS).2
    filter_upwards [hOrigin] with p hp
    refine ⟨fun i ↦ ?_,fun i ↦ bridge_at_duration hT.ne' _ _ _⟩
    simp [brownianTodaPinnedPaths,brownianBridgePath,bridge,centeredBridge,hp i]
  unfold brownianSoftBridgeWindowLaw
  rw [hP]
  exact Measure.ae_smul_measure (hRaw.filter_mono (withDensity_absolutelyContinuous _ _).ae_le) _

end HalfSpaceKPZ.Polymer
