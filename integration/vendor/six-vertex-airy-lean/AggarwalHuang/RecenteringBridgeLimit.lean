import AHPortCompat
import AggarwalHuang.RecenteringCoefficientLimit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# From avoiding bridges to the conditional limit in (20.9)

Proposition 20.1 concerns deterministic bridge boundary data. Its
application in Section 20.1 gives a conditional limit on a measurable
event of probability tending to one.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal ProbabilityTheory Topology

noncomputable section

set_option maxHeartbeats 1000000 in
private theorem ae_condExp_eq_integral_of_conditional_law
    {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : MeasurableSpace Ω}
    (hs : s ≤ mΩ)
    {Z : Ω → X} (hZ : @Measurable Ω X mΩ inferInstance Z) {K : Ω → Measure X}
    (hK : ∀ F : Set X, MeasurableSet F → Measurable[s] (fun z => K z F))
    (hMass : ∀ z, K z univ ≤ 1)
    (hLaw : ∀ (F : Set X), MeasurableSet F → ∀ (E : Set Ω), MeasurableSet[s] E →
      μ (E ∩ Z ⁻¹' F) = ∫⁻ z in E, K z F ∂μ)
    (f : X →ᵇ ℝ) :
    μ[(fun z => f (Z z)) | s] =ᵐ[μ] fun z => ∫ x, f x ∂(K z) := by
  let κ : @Kernel Ω X s inferInstance :=
    ⟨K, Measure.measurable_of_measurable_coe _ hK⟩
  letI : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, hMass⟩⟩
  letI := isFiniteMeasure_trim (μ := μ) hs
  have hM : StronglyMeasurable[s] (fun z => ∫ x, f x ∂(κ z)) :=
    f.continuous.measurable.stronglyMeasurable.integral_kernel
  have hμInt : Integrable (fun z => f (Z z)) μ :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hZ).aestronglyMeasurable
      (Eventually.of_forall fun z => f.norm_coe_le_norm (Z z))
  have hBound (z : Ω) : ‖∫ x, f x ∂(K z)‖ ≤ ‖f‖ := by
    letI : IsFiniteMeasure (K z) := ⟨(hMass z).trans_lt ENNReal.one_lt_top⟩
    have h1 : (K z).real univ ≤ 1 := by
      simpa only [Measure.real, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (hMass z)
    calc
      ‖∫ x, f x ∂(K z)‖ ≤ (K z).real univ * ‖f‖ := by
        simpa only [mul_comm] using norm_integral_le_of_norm_le_const (μ := K z)
          (Eventually.of_forall f.norm_coe_le_norm)
      _ ≤ ‖f‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
  have hInt : Integrable (fun z => ∫ x, f x ∂(K z)) μ :=
    (integrable_const ‖f‖).mono' (hM.mono hs).aestronglyMeasurable
      (Eventually.of_forall hBound)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hs hμInt
    (fun _ _ _ => hInt.integrableOn) ?_ hM.aestronglyMeasurable).symm
  intro E hE _
  let ν := (μ.restrict E).trim hs
  have hComp : @Measure.map Ω X mΩ inferInstance Z (μ.restrict E) = κ ∘ₘ ν := by
    ext F hF
    rw [Measure.map_apply hZ hF, Measure.bind_apply hF κ.aemeasurable,
      Measure.restrict_apply (hZ hF), inter_comm]
    change μ (E ∩ Z ⁻¹' F) = ∫⁻ z, κ z F ∂((μ.restrict E).trim hs)
    rw [lintegral_trim hs (Kernel.measurable_coe κ hF)]
    exact hLaw F hF E hE
  have hCompInt : Integrable f (κ ∘ₘ ν) := by
    rw [← hComp]
    exact (integrable_map_measure f.continuous.measurable.aestronglyMeasurable
      hZ.aemeasurable).mpr hμInt.restrict
  have hIntegrals := Kernel.integral_comp (κ := Kernel.const Unit ν) (η := κ) (a := ())
    (f := (f : X → ℝ))
  rw [Measure.comp_eq_comp_const_apply] at hCompInt
  rw [← integral_map hZ.aemeasurable f.continuous.measurable.aestronglyMeasurable, hComp,
    Measure.comp_eq_comp_const_apply]
  rw [hIntegrals hCompInt]
  change (∫ z, (∫ x, f x ∂(κ z)) ∂(μ.restrict E)) =
    ∫ z, (∫ x, f x ∂(κ z)) ∂((μ.restrict E).trim hs)
  exact integral_trim hs hM

/-- The resampling identity for any bounded continuous test of the
recentered block. -/
theorem condExp_boundaryRecenter_eq_integral
    {d : ℝ} {μ : Measure Ensemble} [IsFiniteMeasure μ]
    (hGibbs : HasBrownianGibbs d μ) (m : ℕ) {T : ℝ} (hT : 0 < T) (f : Block m →ᵇ ℝ) :
    μ[(fun L => f (extractBlock (-T) T 0 m (boundaryRecenter m T L))) |
      exteriorSigma 0 m (-T) T] =ᵐ[μ]
      fun L => ∫ Z, f Z ∂(avoidanceBlockMeasure d (-T) T 0 m (boundaryRecenter m T L)) :=
  ae_condExp_eq_integral_of_conditional_law (μ := μ) (s := exteriorSigma 0 m (-T) T)
    (K := fun L => avoidanceBlockMeasure d (-T) T 0 m (boundaryRecenter m T L))
    (exteriorSigma_le 0 m (-T) T)
    ((measurable_extractBlock (-T) T 0 m).comp (measurable_boundaryRecenter m T))
    (fun _ hF => (conditional_boundaryRecenter hGibbs m hT hF).1)
    (fun L => avoidanceBlockMeasure_univ_le_one d (-T) T 0 m (boundaryRecenter m T L))
    (fun _ hF => (conditional_boundaryRecenter hGibbs m hT hF).2) f

/-- A measurable block event has the same mass after integrating its
Brownian Gibbs conditional law against the full ensemble. -/
theorem measure_extractBlock_eq_lintegral
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {a b : ℝ} (hab : a < b) (k m : ℕ) {A : Set (Block m)} (hA : MeasurableSet A) :
    μ (extractBlock a b k m ⁻¹' A) =
      ∫⁻ Z, avoidanceBlockMeasure 1 a b k m Z A ∂μ := by
  have h := ((hG.2.2 a b k m hab).2 A hA).2 univ MeasurableSet.univ
  simpa only [univ_inter, Measure.restrict_univ] using h

/-- The rank (N=(n+1)^{15}) represented as a zero-based index. -/
def prop20Bottom (n : ℕ) : ℕ := (n + 1) ^ 15 - 1

/-- The time radius (T=(n+1)^{1/3}). The sequence starts at paper index one. -/
def prop20Radius (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 / 3 : ℝ)

theorem one_le_prop20Radius (n : ℕ) : 1 ≤ prop20Radius n :=
  Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by norm_num)

theorem pos_prop20Radius (n : ℕ) : 0 < prop20Radius n := zero_lt_one.trans_le (one_le_prop20Radius n)

theorem tendsto_prop20Radius : Tendsto prop20Radius atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

theorem tendsto_prop20Bottom : Tendsto prop20Bottom atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun k => ⟨k, fun n hn => hn.trans ?_⟩
  have h : n + 1 ≤ (n + 1) ^ 15 := le_self_pow₀ (by omega) (by decide)
  unfold prop20Bottom
  omega

def prop20EndpointTolerance (n i : ℕ) : ℝ :=
  (Real.log ((n : ℝ) + 1)) ^ (5 / 2 : ℝ) * ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))

def prop20FloorTolerance (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 8

def prop20GoodExterior (n : ℕ) : Set Ensemble :=
  goodRecenteredBoundary (prop20Bottom n) (prop20Radius n)
    (prop20EndpointTolerance n) (prop20FloorTolerance n)

theorem measurableSet_prop20GoodExterior (n : ℕ) :
    MeasurableSet[exteriorSigma 0 (prop20Bottom n) (-prop20Radius n) (prop20Radius n)]
      (prop20GoodExterior n) :=
  measurableSet_goodRecenteredBoundary _ _ _ _

/-- Exact restriction of all evaluation sites to the resampled block. -/
def SitesInBlock {k : ℕ} (m : ℕ) (T : ℝ) (sites : Fin k → ℕ × ℝ) : Prop :=
  ∀ i, (sites i).1 ≤ m ∧ (sites i).2 ∈ Icc (-T) T

theorem eventually_sitesInProp20Block {k : ℕ} (sites : Fin k → ℕ × ℝ) :
    ∀ᶠ n in atTop, SitesInBlock (prop20Bottom n) (prop20Radius n) sites := by
  apply eventually_all.2
  intro i
  filter_upwards [tendsto_prop20Bottom.eventually_ge_atTop (sites i).1,
    tendsto_prop20Radius.eventually_ge_atTop |(sites i).2|] with n hRank hTime
  exact ⟨hRank, abs_le.mp hTime⟩

/-- Evaluate a block at given line indices and physical times. -/
def evalTopBlock {k m : ℕ} {T : ℝ} (hT : 0 < T)
    (sites : Fin k → ℕ × ℝ) (hW : SitesInBlock m T sites) : C(Block m, Fin k → ℝ) where
  toFun Z i :=
    Z ⟨(sites i).1, Nat.lt_succ_of_le (hW i).1⟩
      (unitTimeOfInterval (-T) T ((neg_lt_zero.mpr hT).trans hT) ⟨(sites i).2, (hW i).2⟩)
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (continuous_eval_const _).comp (continuous_apply _)

theorem evalTopBlock_extractBlock {k m : ℕ} {T : ℝ} (hT : 0 < T)
    (sites : Fin k → ℕ × ℝ) (hW : SitesInBlock m T sites) (L : Ensemble) :
    evalTopBlock hT sites hW (extractBlock (-T) T 0 m L) = finiteEval sites L := by
  funext i
  have hTime : physicalTime (-T) T
      (unitTimeOfInterval (-T) T ((neg_lt_zero.mpr hT).trans hT) ⟨(sites i).2, (hW i).2⟩) =
      (sites i).2 := by
    rw [physicalTime_apply, unitTimeOfInterval_val]
    field_simp [show T - -T ≠ 0 by linarith]
    ring
  simp [evalTopBlock, extractBlock, finiteEval, hTime]

/-- Integrating a Gibbs block kernel recovers the ensemble cylinder test. -/
theorem integral_finiteEval_eq_topGibbs
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {k m : ℕ} {T : ℝ} (hT : 0 < T) (sites : Fin k → ℕ × ℝ)
    (hW : SitesInBlock m T sites) (f : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ L, f (finiteEval sites L) ∂μ) =
      ∫ L, (∫ Z, f (evalTopBlock hT sites hW Z)
        ∂(avoidanceBlockMeasure 1 (-T) T 0 m L)) ∂μ := by
  let test := f.compContinuous (evalTopBlock hT sites hW)
  have hab : -T < T := (neg_lt_zero.mpr hT).trans hT
  have hKernel := (hG.2.2 (-T) T 0 m hab).2
  have h := ae_condExp_eq_integral_of_conditional_law (μ := μ)
    (s := exteriorSigma 0 m (-T) T)
    (Z := extractBlock (-T) T 0 m) (K := avoidanceBlockMeasure 1 (-T) T 0 m)
    (exteriorSigma_le 0 m (-T) T) (measurable_extractBlock (-T) T 0 m)
    (fun _ hF => (hKernel _ hF).1)
    (fun L => avoidanceBlockMeasure_univ_le_one 1 (-T) T 0 m L)
    (fun _ hF => (hKernel _ hF).2) test
  simp only [test, BoundedContinuousFunction.compContinuous_apply,
    evalTopBlock_extractBlock] at h
  rw [← integral_congr_ae h, integral_condExp (exteriorSigma_le 0 m (-T) T)]

/-- The two bounds on deterministic boundary data in (20.1) and (20.2). -/
def FitsProp20Boundary (n : ℕ) (L : Ensemble) : Prop :=
  let m := prop20Bottom n
  let T := prop20Radius n
  (∀ i : Fin (m + 1),
      |L i (-T) - airyReferenceHeight i (-T)| + |L i T - airyReferenceHeight i T| ≤
        (Real.log ((n : ℝ) + 1)) ^ 3 * ((i.val : ℝ) + 1) ^ (-(1 / 3 : ℝ))) ∧
    (∀ t ∈ Icc (-T) T, |L (m + 1) t - L m (-T)| ≤ prop20FloorTolerance n)

theorem eventually_prop20GoodExterior_fits :
    ∀ᶠ n in atTop, ∀ L ∈ prop20GoodExterior n,
      FitsProp20Boundary n (boundaryRecenter (prop20Bottom n) (prop20Radius n) L) := by
  have hLog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [hLog.eventually_ge_atTop 4] with n hn L hL
  change _ ∧ _ at hL
  refine ⟨fun i => ?_, hL.2⟩
  let l := Real.log ((n : ℝ) + 1)
  have hp : 0 ≤ l := by dsimp [l]; linarith
  have hs : 2 ≤ Real.sqrt l := (Real.le_sqrt (by norm_num) hp).2 (by dsimp [l]; linarith)
  have hR : l ^ (5 / 2 : ℝ) * Real.sqrt l = l ^ (3 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num)]
    norm_num
  have hLogBound : 2 * l ^ (5 / 2 : ℝ) ≤ l ^ (3 : ℕ) := by
    rw [← hR]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hp _)
  have h := add_le_add (hL.1 i).1 (hL.1 i).2
  refine h.trans ?_
  unfold prop20EndpointTolerance
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hLogBound (Real.rpow_nonneg (by positivity) _)

/-- The finite-evaluation implication of Proposition 20.1, stated
uniformly for its deterministic admissible boundary data. -/
def HasProp20BridgeLimit (S : Measure Ensemble) : Prop :=
  ∀ (k : ℕ) (sites : Fin k → ℕ × ℝ) (f : (Fin k → ℝ) →ᵇ ℝ) (ε : ℝ), 0 < ε →
    ∀ᶠ n in atTop,
      ∀ (hW : SitesInBlock (prop20Bottom n) (prop20Radius n) sites) (L : Ensemble),
        FitsProp20Boundary n L →
        0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L
          {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L Z} →
        ‖(∫ Z, f (evalTopBlock (pos_prop20Radius n) sites hW Z)
          ∂(avoidanceBlockMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L)) -
          (∫ L', f (finiteEval sites L') ∂S)‖ ≤ ε

/-- The high-probability exterior input and the deterministic bridge
limit imply (20.9), with integration over the exceptional event. -/
theorem HasProp20BridgeLimit.conditionalRecenteringLimit
    {μ S : Measure Ensemble} [IsProbabilityMeasure μ] [IsProbabilityMeasure S]
    (hBridge : HasProp20BridgeLimit S) (hGibbs : HasBrownianGibbs 1 μ)
    (hGood : Tendsto (fun n => μ (prop20GoodExterior n)) atTop (𝓝 1)) :
    HasConditionalRecenteringLimit μ S prop20Bottom prop20Radius := by
  intro k sites f
  let c := ∫ L, f (finiteEval sites L) ∂S
  let G := prop20GoodExterior
  let F (n : ℕ) (L : Ensemble) := f (finiteEval sites (boundaryRecenter (prop20Bottom n) (prop20Radius n) L))
  let s n := exteriorSigma 0 (prop20Bottom n) (-prop20Radius n) (prop20Radius n)
  let H (n : ℕ) (L : Ensemble) := ‖μ[F n | s n] L - c‖
  have hG (n : ℕ) : MeasurableSet (G n) :=
    exteriorSigma_le 0 (prop20Bottom n) (-prop20Radius n) (prop20Radius n)
      _ (measurableSet_prop20GoodExterior n)
  have hC : ‖c‖ ≤ ‖f‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := S)
      (Eventually.of_forall fun L => f.norm_coe_le_norm (finiteEval sites L))
    simpa only [c, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h
  have hUniform (n : ℕ) : ∀ᵐ L ∂μ, H n L ≤ 2 * ‖f‖ := by
    have hF : ∀ᵐ L ∂μ, |F n L| ≤ ↑(‖f‖₊) :=
      Eventually.of_forall fun L => f.norm_coe_le_norm (finiteEval sites (boundaryRecenter _ _ L))
    filter_upwards [ae_bdd_condExp_of_ae_bdd (m := s n) hF] with L hL
    exact (norm_sub_le _ _).trans (by
      have hL' : ‖μ[F n | s n] L‖ ≤ ‖f‖ := hL
      linarith)
  have hTail : Tendsto (fun n => (μ (G n)ᶜ).toReal) atTop (𝓝 0) := by
    have h : Tendsto (fun n => μ (G n)ᶜ) atTop (𝓝 0) := by
      have hone : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop (𝓝 1) := tendsto_const_nhds
      simpa only [measure_compl (hG _) (measure_ne_top _ _), measure_univ, tsub_self] using
        ENNReal.Tendsto.sub hone hGood (Or.inr ENNReal.one_ne_top)
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  change Tendsto (fun n => ∫ L, H n L ∂μ) atTop (𝓝 0)
  apply tendsto_order.2
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (integral_nonneg fun _ => norm_nonneg _),
    fun ε hε => ?_⟩
  have hHalf : 0 < ε / 2 := half_pos hε
  have hTail' : Tendsto (fun n => ε / 2 + (2 * ‖f‖) * (μ (G n)ᶜ).toReal) atTop
      (𝓝 (ε / 2)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hTail.const_mul (2 * ‖f‖))
  filter_upwards [eventually_sitesInProp20Block sites, hBridge k sites f (ε / 2) hHalf,
    eventually_prop20GoodExterior_fits, hTail'.eventually (gt_mem_nhds (half_lt_self hε))]
    with n hW hn hFit hSmall
  have hT := pos_prop20Radius n
  let r := boundaryRecenter (prop20Bottom n) (prop20Radius n)
  let test := f.compContinuous (evalTopBlock hT sites hW)
  have hCond := condExp_boundaryRecenter_eq_integral hGibbs (prop20Bottom n) hT test
  simp only [test, BoundedContinuousFunction.compContinuous_apply,
    evalTopBlock_extractBlock] at hCond
  have hPos := (hGibbs.2.2 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n)
    ((neg_lt_zero.mpr hT).trans hT)).1
  have hBound : ∀ᵐ L ∂μ, H n L ≤ ε / 2 + (G n)ᶜ.indicator (fun _ : Ensemble => 2 * ‖f‖) L := by
    filter_upwards [hUniform n, hCond, hPos] with L hFull hLaw hAcc
    by_cases hL : L ∈ G n
    · rw [indicator_of_notMem (by simpa using hL), add_zero]
      have hAcc' : 0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0
          (prop20Bottom n) (r L)
          {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) (r L) Z} := by
        simpa only [r, boundaryRecenter, blockBridgeMeasure_acceptance_affineShift] using hAcc
      change ‖μ[F n | s n] L - c‖ ≤ _
      rw [hLaw]
      exact hn hW (r L) (hFit L hL) hAcc'
    · rw [indicator_of_mem (by simpa using hL)]
      linarith
  have hH : Integrable (H n) μ := (integrable_condExp.sub (integrable_const c)).norm
  have hE := (integrable_const (μ := μ) (2 * ‖f‖)).indicator (hG n).compl
  have hInt := integral_mono_ae hH ((integrable_const (ε / 2)).add hE) hBound
  change (∫ L, H n L ∂μ) ≤ ∫ L, (ε / 2 + (G n)ᶜ.indicator (fun _ => 2 * ‖f‖) L) ∂μ at hInt
  rw [integral_add (integrable_const (ε / 2)) hE, integral_indicator (hG n).compl] at hInt
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    Measure.restrict_apply_univ, smul_eq_mul, one_mul] at hInt
  rw [mul_comm (μ (G n)ᶜ).toReal] at hInt
  exact hInt.trans_lt hSmall

/-- Apply the verified §20.1 argument with the exact rank and time scales. -/
theorem independentAffineAiryShift_of_prop20BridgeLimit
    {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hGibbs : HasBrownianGibbs 1 μ)
    (hBridge : HasProp20BridgeLimit ((A : Measure Ensemble).map scaledParabolicAiry))
    (hGood : Tendsto (fun n => μ (prop20GoodExterior n)) atTop (𝓝 1))
    (hRig : HasSummableAiryEndpointErrors ((A : Measure Ensemble).map scaledParabolicAiry)
      prop20Bottom prop20Radius) : HasIndependentAffineAiryShift μ := by
  letI : IsProbabilityMeasure ((A : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  exact independentAffineAiryShift_of_recentering_and_rigidity hA one_le_prop20Radius
    (hBridge.conditionalRecenteringLimit hGibbs hGood) hRig

end

end AggarwalHuang
