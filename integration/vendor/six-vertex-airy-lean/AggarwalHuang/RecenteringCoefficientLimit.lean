import AHPortCompat
import AggarwalHuang.AffineMixture
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Convergence of the exterior slope and intercept

The proof of (20.10)–(20.13) compares every member of a finite window of
coefficients to a later reference coefficient. A discarded endpoint
event is the union of the two exceptional endpoint events.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

private theorem ae_eventually_pairwise_close {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {μ : Measure Ω} (Z : ℕ → Ω → X) {ε : ℝ}
    {b : ℕ → ℝ≥0∞} (hb : (∑' n, b n) ≠ ∞)
    (h : ∀ n, ∀ᶠ M in atTop, μ {z | ε / 2 ≤ dist (Z n z) (Z M z)} ≤ b n) :
    ∀ᵐ z ∂μ, ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, dist (Z i z) (Z j z) < ε := by
  let W (k l : ℕ) : Set Ω :=
    {z | ∃ i < l, ∃ j < l, ε ≤ dist (Z (i + k) z) (Z (j + k) z)}
  let B (k : ℕ) : Set Ω := ⋃ l, W k l
  have hWindow (k l : ℕ) : μ (W k l) ≤ ∑ i ∈ Finset.range l, b (i + k) := by
    obtain ⟨M, hM⟩ := (eventually_all.2
      (fun i : Fin l => h (i.val + k))).exists
    let bad (i : ℕ) : Set Ω := {z | ε / 2 ≤ dist (Z (i + k) z) (Z M z)}
    have hSub : W k l ⊆ ⋃ i ∈ Finset.range l, bad i := by
      rintro z ⟨i, hi, j, hj, hDist⟩
      by_cases hA : ε / 2 ≤ dist (Z (i + k) z) (Z M z)
      · exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hA⟩
      · have hB : ε / 2 ≤ dist (Z (j + k) z) (Z M z) := by
          have hTri := dist_triangle_right (Z (i + k) z) (Z (j + k) z) (Z M z)
          linarith
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hB⟩
    exact ((measure_mono hSub).trans (measure_biUnion_finset_le _ _)).trans
      (Finset.sum_le_sum fun i hi => hM ⟨i, Finset.mem_range.mp hi⟩)
  have hTail (k : ℕ) : μ (B k) ≤ ∑' i, b (i + k) := by
    have hMono : Monotone (W k) := by
      intro l l' hll' z hz
      obtain ⟨i, hi, j, hj, hDist⟩ := hz
      exact ⟨i, hi.trans_le hll', j, hj.trans_le hll', hDist⟩
    change μ (⋃ l, W k l) ≤ _
    rw [hMono.measure_iUnion]
    exact iSup_le fun l => (hWindow k l).trans (ENNReal.sum_le_tsum _)
  have hNull : μ (⋂ k, B k) = 0 := by
    apply le_antisymm _ zero_le
    apply ge_of_tendsto (ENNReal.tendsto_sum_nat_add b hb)
    exact Eventually.of_forall fun k => (measure_mono (iInter_subset B k)).trans (hTail k)
  have hGood : ∀ᵐ z ∂μ, z ∉ ⋂ k, B k := by
    simpa only [ae_iff, not_not, setOf_mem_eq] using hNull
  filter_upwards [hGood] with z hz
  simp only [mem_iInter, not_forall] at hz
  obtain ⟨k, hk⟩ := hz
  refine ⟨k, fun i hi j hj => lt_of_not_ge fun hLarge => hk ?_⟩
  apply mem_iUnion.mpr
  refine ⟨max i j + 1, i - k, by omega, j - k, by omega, ?_⟩
  simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using hLarge

/-- Summable eventual bounds against a later reference give a measurable
almost-sure limit. The comparisons can start at different reference
indices for different fixed members of the sequence. -/
theorem exists_ae_limit_of_summable_comparisons
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] {μ : Measure Ω} {Z : ℕ → Ω → X}
    (hZ : ∀ n, Measurable (Z n))
    (h : ∀ ε > 0, ∃ b : ℕ → ℝ≥0∞, (∑' i, b i) ≠ ∞ ∧
      ∀ n, ∀ᶠ M in atTop, μ {z | ε ≤ dist (Z n z) (Z M z)} ≤ b n) :
    ∃ a : Ω → X, Measurable a ∧ ∀ᵐ z ∂μ, Tendsto (fun n => Z n z) atTop (𝓝 (a z)) := by
  let e (j : ℕ) : ℝ := 1 / (j + 1)
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  have hGood (j : ℕ) : ∀ᵐ z ∂μ, ∃ k : ℕ, ∀ r ≥ k, ∀ s ≥ k, dist (Z r z) (Z s z) < e j := by
    obtain ⟨b, hsum, htail⟩ := h (e j / 2) (half_pos (he j))
    exact ae_eventually_pairwise_close Z hsum htail
  apply measurable_limit_of_tendsto_metrizable_ae (fun n => (hZ n).aemeasurable)
  filter_upwards [ae_all_iff.2 hGood] with z hz
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hz j
  exact ⟨k, fun r hr s hs => (hk r hr s hs).trans hj⟩

/-- The larger of the two rank-dependent endpoint errors. -/
def endpointError (m : ℕ) (T : ℝ) (L : Ensemble) : ℝ :=
  max |L m (-T) - airyReferenceHeight m (-T)| |L m T - airyReferenceHeight m T|

/-- The exact relation between comparison of the shift coefficients
and the two endpoint errors in (20.11)–(20.13). -/
theorem dist_boundaryCoefficients_le_endpointError
    (m m' : ℕ) {T : ℝ} (hT : 1 ≤ T) (T' : ℝ) (L : Ensemble) :
    dist (boundaryCoefficients m T L) (boundaryCoefficients m' T' L) ≤
      endpointError m T (boundaryRecenter m' T' L) := by
  let R := boundaryRecenter m' T' L
  let a := R m (-T) - airyReferenceHeight m (-T)
  let b := R m T - airyReferenceHeight m T
  let E := endpointError m T R
  have hA : |a| ≤ E := le_max_left _ _
  have hB : |b| ≤ E := le_max_right _ _
  have hE : 0 ≤ E := (abs_nonneg a).trans hA
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hSlope :
      boundarySlope m T L - boundarySlope m' T' L = (b - a) / (2 * T) := by
    have h := boundarySlope_affineShift m hT' (-boundarySlope m' T' L)
      (-boundaryIntercept m' T' L) L
    change boundarySlope m T R = _ at h
    rw [sub_eq_add_neg, ← h]
    simp only [a, b, boundarySlope, airyReferenceHeight_neg]
    ring
  have hIntercept :
      boundaryIntercept m T L - boundaryIntercept m' T' L = (a + b) / 2 := by
    have h := boundaryIntercept_affineShift m T (-boundarySlope m' T' L)
      (-boundaryIntercept m' T' L) L
    change boundaryIntercept m T R = _ at h
    rw [sub_eq_add_neg, ← h]
    simp only [a, b, boundaryIntercept, airyReferenceHeight_neg]
    ring
  rw [Prod.dist_eq]
  change max _ _ ≤ E
  simp only [boundaryCoefficients, Real.dist_eq, hSlope, hIntercept, max_le_iff]
  constructor
  · rw [abs_div, abs_of_pos (mul_pos (by norm_num) hT'), div_le_iff₀ (mul_pos (by norm_num) hT')]
    calc
      |b - a| ≤ |b| + |a| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le b (-a)
      _ ≤ E * (2 * T) := by nlinarith [mul_nonneg hE (sub_nonneg.mpr hT)]
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (abs_add_le a b).trans (by linarith)

/-- The summability consequence of the Airy rigidity bound in Lemma 4.34
at the bottom resampled ranks of Section 20.1. -/
def HasSummableAiryEndpointErrors (S : Measure Ensemble) (m : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ ε > 0, (∑' n, S {L | ε ≤ endpointError (m n) (T n) L}) ≠ ∞

theorem HasConditionalRecenteringLimit.tendsto_observationLaw
    {μ S : Measure Ensemble} [IsProbabilityMeasure μ] [IsProbabilityMeasure S]
    {m : ℕ → ℕ} {T : ℕ → ℝ} (hCond : HasConditionalRecenteringLimit μ S m T)
    {k : ℕ} (sites : Fin k → ℕ × ℝ) :
    Tendsto (fun n => ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ensemble)
      (fun L => finiteEval sites (boundaryRecenter (m n) (T n) L)))
      atTop (𝓝 (ProbabilityMeasure.map (⟨S, inferInstance⟩ : ProbabilityMeasure Ensemble)
        (finiteEval sites))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F (n : ℕ) (L : Ensemble) := f (finiteEval sites (boundaryRecenter (m n) (T n) L))
  let c := ∫ L', f (finiteEval sites L') ∂S
  let σ (n : ℕ) := exteriorSigma 0 (m n) (-T n) (T n)
  have hMap (n : ℕ) :
      (∫ z, f z ∂(μ.map (finiteEval sites ∘ boundaryRecenter (m n) (T n)))) = ∫ L, F n L ∂μ :=
    integral_map (((measurable_finiteEval sites).comp
      (measurable_boundaryRecenter _ _)).aemeasurable) f.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun n => ∫ z, f z ∂(μ.map (finiteEval sites ∘ boundaryRecenter (m n) (T n))))
    atTop (𝓝 (∫ z, f z ∂S.map (finiteEval sites)))
  rw [integral_map (measurable_finiteEval sites).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  change Tendsto _ atTop (𝓝 c)
  simp_rw [hMap]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hBound (n : ℕ) : ‖(∫ L, F n L ∂μ) - c‖ ≤ ∫ L, ‖μ[F n | σ n] L - c‖ ∂μ := by
    have hσ := exteriorSigma_le 0 (m n) (-T n) (T n)
    letI := isFiniteMeasure_trim (μ := μ) hσ
    rw [← integral_condExp (m := σ n) (μ := μ) (f := F n) hσ]
    have hc : (∫ _ : Ensemble, c ∂μ) = c := by simp
    calc
      ‖(∫ L, μ[F n | σ n] L ∂μ) - c‖ =
          ‖∫ L, (μ[F n | σ n] L - c) ∂μ‖ := by
        rw [integral_sub integrable_condExp (integrable_const c), hc]
      _ ≤ _ := norm_integral_le_integral_norm _
  exact squeeze_zero (fun _ => norm_nonneg _) hBound (hCond k sites f)

/-- Close the coefficient-convergence step of (20.10)–(20.13) from the
conditional Airy limit and the summability at the remote endpoints. -/
theorem exists_boundaryCoefficients_limit
    {μ S : Measure Ensemble} [IsProbabilityMeasure μ] [IsProbabilityMeasure S]
    {m : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ n, 1 ≤ T n)
    (hCond : HasConditionalRecenteringLimit μ S m T)
    (hRig : HasSummableAiryEndpointErrors S m T) :
    ∃ a : Ensemble → ℝ × ℝ, Measurable a ∧
      ∀ᵐ L ∂μ, Tendsto (fun n => boundaryCoefficients (m n) (T n) L) atTop (𝓝 (a L)) := by
  apply exists_ae_limit_of_summable_comparisons
    (fun n => (measurable_boundaryCoefficients_exterior (m n) (T n)).mono
      (exteriorSigma_le 0 (m n) (-T n) (T n)) le_rfl)
  intro ε hε
  obtain ⟨δ, hδ, hδSum⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero ℕ
  let target (n : ℕ) := {L : Ensemble | ε ≤ endpointError (m n) (T n) L}
  refine ⟨fun n => S (target n) + δ n, ?_, fun n => ?_⟩
  · rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hRig ε hε, (hδSum.trans ENNReal.one_lt_top).ne⟩
  let sites : Fin 2 → ℕ × ℝ := ![(m n, -T n), (m n, T n)]
  let error (z : Fin 2 → ℝ) := max |z 0 - airyReferenceHeight (m n) (-T n)|
    |z 1 - airyReferenceHeight (m n) (T n)|
  have hError : Continuous error := by
    exact (((continuous_apply 0).sub continuous_const).abs).max
      (((continuous_apply 1).sub continuous_const).abs)
  let C : Set (Fin 2 → ℝ) := {z | ε ≤ error z}
  have hClosed : IsClosed C := isClosed_le continuous_const hError
  have hSite (L : Ensemble) : error (finiteEval sites L) = endpointError (m n) (T n) L := rfl
  have hPort := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (HasConditionalRecenteringLimit.tendsto_observationLaw hCond sites) hClosed
  change limsup (fun i => (μ.map (finiteEval sites ∘ boundaryRecenter (m i) (T i))) C) atTop ≤
    (S.map (finiteEval sites)) C at hPort
  simp only [Measure.map_apply ((measurable_finiteEval sites).comp (measurable_boundaryRecenter _ _))
      hClosed.measurableSet,
    Measure.map_apply (measurable_finiteEval sites) hClosed.measurableSet,
    preimage_setOf_eq, Function.comp_apply, hSite, C] at hPort
  have hEventually := eventually_lt_of_limsup_lt
    (hPort.trans_lt (ENNReal.lt_add_right (measure_ne_top S (target n)) (hδ n).ne'))
  filter_upwards [hEventually] with M hM
  apply le_trans (measure_mono ?_) hM.le
  intro L hL
  exact le_trans hL (dist_boundaryCoefficients_le_endpointError (m n) (m M) (hT n) (T M) L)

/-- Proposition 3.20 with its remaining analytic inputs isolated as
the conditional limit and the endpoint estimates. -/
theorem independentAffineAiryShift_of_recentering_and_rigidity
    {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {m : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ n, 1 ≤ T n)
    (hCond : HasConditionalRecenteringLimit μ ((A : Measure Ensemble).map scaledParabolicAiry) m T)
    (hRig : HasSummableAiryEndpointErrors ((A : Measure Ensemble).map scaledParabolicAiry) m T) :
    HasIndependentAffineAiryShift μ := by
  letI : IsProbabilityMeasure ((A : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  obtain ⟨a, ha, hCoeff⟩ := exists_boundaryCoefficients_limit hT hCond hRig
  exact independentAffineAiryShift_of_conditionalRecenteringLimit hA ha hCoeff hCond

end

end AggarwalHuang
