import Mathlib.MeasureTheory.Order.Group.Lattice
import AggarwalHuang.AffineGibbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Affine recentering at the exterior endpoints

Section 20.1, equations (20.3)–(20.5), of Aggarwal–Huang. The bottom
resampled curve has zero-based index `m`, so its paper rank is `m + 1`.
The paper chooses `m + 1 = n^15` and `T = n^(1/3)`.
-/

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem measurable_eval_exterior (k m i : ℕ) (a b t : ℝ)
    (ht : ¬ (i ∈ Icc k (k + m) ∧ t ∈ Ioo a b)) :
    Measurable[exteriorSigma k m a b, inferInstance] (fun L : Ensemble => L i t) := by
  rw [measurable_iff_comap_le, exteriorSigma]
  exact le_iSup_of_le i (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

theorem avoidanceBlockMeasure_univ_le_one (d a b : ℝ) (k m : ℕ) (L : Ensemble) :
    avoidanceBlockMeasure d a b k m L univ ≤ 1 := by
  by_cases h : 0 < blockBridgeMeasure d a b k m L {Z | AcceptsBlock a b k m L Z}
  · letI := avoidanceBlockMeasure_isProbability d a b k m L h
    rw [measure_univ]
  · have hzero := nonpos_iff_eq_zero.mp (not_lt.mp h)
    simp [avoidanceBlockMeasure, hzero]

private theorem measurable_shiftBlock_with_parameters {α : Type*} [MeasurableSpace α]
    {m : ℕ} {p q : α → ℝ} {Z : α → Block m}
    (hp : Measurable p) (hq : Measurable q) (hZ : Measurable Z) (a b : ℝ) :
    Measurable (fun x => affineShiftBlock (p x) (q x) a b (Z x)) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun x => Z x i +
      (p x • physicalTime a b + ContinuousMap.const Brownian.UnitTime (q x)))
  exact ((measurable_pi_apply i).comp hZ).add ((hp.smul measurable_const).add
    (ContinuousMap.continuous_const'.measurable.comp hq))

/-- Exterior-measurable affine shifts may be made after conditioning a
Brownian Gibbs sample on the exterior of the block. -/
theorem HasBrownianGibbs.conditional_affineShift {d : ℝ} {μ : Measure Ensemble} [IsFiniteMeasure μ]
    (hGibbs : HasBrownianGibbs d μ) {a b : ℝ} (hab : a < b) (k m : ℕ)
    {p q : Ensemble → ℝ}
    (hp : Measurable[exteriorSigma k m a b, inferInstance] p)
    (hq : Measurable[exteriorSigma k m a b, inferInstance] q)
    {F : Set (Block m)} (hF : MeasurableSet F) :
    Measurable[exteriorSigma k m a b, inferInstance]
      (fun L => avoidanceBlockMeasure d a b k m (affineShift (p L) (q L) L) F) ∧
      ∀ E : Set Ensemble, MeasurableSet[exteriorSigma k m a b] E →
        μ (E ∩ (fun L => extractBlock a b k m (affineShift (p L) (q L) L)) ⁻¹' F) =
          ∫⁻ L in E, avoidanceBlockMeasure d a b k m (affineShift (p L) (q L) L) F ∂μ := by
  let mExt := exteriorSigma k m a b
  let mJoint := @MeasurableSpace.prod Ensemble (Block m) mExt inferInstance
  have hExt := exteriorSigma_le k m a b
  have hGiven := (hGibbs.2.2 a b k m hab).2
  let κ : @Kernel Ensemble (Block m) mExt inferInstance :=
    ⟨avoidanceBlockMeasure d a b k m,
      Measure.measurable_of_measurable_coe _ (fun G hG => (hGiven G hG).1)⟩
  letI : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, avoidanceBlockMeasure_univ_le_one d a b k m⟩⟩
  let graph (L : Ensemble) : Ensemble × Block m := (L, extractBlock a b k m L)
  have hGraph : @Measurable Ensemble (Ensemble × Block m) MeasurableSpace.pi mJoint graph :=
    (measurable_id'' hExt).prod (measurable_extractBlock a b k m)
  have hLaw : @Measure.map Ensemble (Ensemble × Block m) MeasurableSpace.pi mJoint graph μ =
      (μ.trim hExt) ⊗ₘ κ := by
    letI := @Measure.isFiniteMeasure_map Ensemble (Ensemble × Block m) mJoint
      MeasurableSpace.pi μ inferInstance graph
    apply Measure.ext_prod
    intro E G hE hG
    rw [Measure.map_apply hGraph (hE.prod hG), Measure.compProd_apply_prod hE hG,
      restrict_trim hExt μ hE, lintegral_trim hExt (Kernel.measurable_coe κ hG)]
    exact (hGiven G hG).2 E hE
  let shifted (z : Ensemble × Block m) : Block m := affineShiftBlock (p z.1) (q z.1) a b z.2
  have hShift : @Measurable (Ensemble × Block m) (Block m) mJoint inferInstance shifted :=
    measurable_shiftBlock_with_parameters (hp.comp measurable_fst) (hq.comp measurable_fst)
      measurable_snd a b
  have hSection (L : Ensemble) :
      κ L (Prod.mk L ⁻¹' (shifted ⁻¹' F)) =
        avoidanceBlockMeasure d a b k m (affineShift (p L) (q L) L) F :=
    (avoidanceBlockMeasure_affineShift (p L) (q L) d a b k m L F hF).symm
  have hKernel := Kernel.measurable_kernel_prodMk_left (κ := κ) (hShift hF)
  simp_rw [hSection] at hKernel
  refine ⟨hKernel, fun E hE => ?_⟩
  let Q := @Set.preimage (Ensemble × Block m) Ensemble Prod.fst E ∩ shifted ⁻¹' F
  have hQ : @MeasurableSet (Ensemble × Block m) mJoint Q :=
    (measurable_fst hE).inter (hShift hF)
  have h := congrArg (fun ν : @Measure (Ensemble × Block m) mJoint => ν Q) hLaw
  rw [Measure.map_apply hGraph hQ, Measure.compProd_apply hQ] at h
  have hPre : graph ⁻¹' Q =
      E ∩ (fun L => extractBlock a b k m (affineShift (p L) (q L) L)) ⁻¹' F := by
    ext L
    simp only [Q, graph, shifted, mem_preimage, mem_inter_iff, extractBlock_affineShift]
  rw [hPre] at h
  refine h.trans ?_
  calc
    _ = ∫⁻ L, E.indicator
        (fun L => avoidanceBlockMeasure d a b k m (affineShift (p L) (q L) L) F) L
        ∂(μ.trim hExt) := by
      apply lintegral_congr
      intro L
      by_cases hL : L ∈ E
      · rw [indicator_of_mem hL, ← hSection L]
        congr 1
        ext Z
        simp [Q, hL]
      · rw [indicator_of_notMem hL]
        suffices Prod.mk L ⁻¹' Q = ∅ by simp [this]
        ext Z
        simp [Q, hL]
    _ = _ := by
      rw [lintegral_indicator hE, restrict_trim hExt μ hE, lintegral_trim hExt hKernel]

end SixVertexJams.LineEnsemble

namespace AggarwalHuang

open MeasureTheory Set SixVertexJams.LineEnsemble

noncomputable section

/-- The diffusion-one Airy reference height at zero-based index `i`. -/
def airyReferenceHeight (i : ℕ) (t : ℝ) : ℝ :=
  -(t ^ 2 / Real.sqrt 2) -
    (2 : ℝ) ^ (-(7 / 6 : ℝ)) * (3 * Real.pi) ^ (2 / 3 : ℝ) *
      ((i : ℝ) + 1) ^ (2 / 3 : ℝ)

@[simp]
theorem airyReferenceHeight_neg (i : ℕ) (t : ℝ) :
    airyReferenceHeight i (-t) = airyReferenceHeight i t := by
  simp [airyReferenceHeight]

/-- The secant slope of the last resampled curve. -/
def boundarySlope (m : ℕ) (T : ℝ) (L : Ensemble) : ℝ :=
  (L m T - L m (-T)) / (2 * T)

/-- The endpoint average after subtracting the Airy reference height. -/
def boundaryIntercept (m : ℕ) (T : ℝ) (L : Ensemble) : ℝ :=
  (L m (-T) + L m T) / 2 - airyReferenceHeight m T

theorem measurable_boundarySlope_exterior (m : ℕ) (T : ℝ) :
    Measurable[exteriorSigma 0 m (-T) T, inferInstance] (boundarySlope m T) := by
  unfold boundarySlope
  exact ((measurable_eval_exterior 0 m m (-T) T T (by simp)).sub
    (measurable_eval_exterior 0 m m (-T) T (-T) (by simp))).div_const _

theorem measurable_boundaryIntercept_exterior (m : ℕ) (T : ℝ) :
    Measurable[exteriorSigma 0 m (-T) T, inferInstance] (boundaryIntercept m T) := by
  unfold boundaryIntercept
  exact (((measurable_eval_exterior 0 m m (-T) T (-T) (by simp)).add
    (measurable_eval_exterior 0 m m (-T) T T (by simp))).div_const _).sub measurable_const

/-- Remove the exterior affine part from every curve, as in (20.4). -/
def boundaryRecenter (m : ℕ) (T : ℝ) (L : Ensemble) : Ensemble :=
  affineShift (-boundarySlope m T L) (-boundaryIntercept m T L) L

theorem measurable_boundaryRecenter (m : ℕ) (T : ℝ) :
    Measurable (boundaryRecenter m T) := by
  apply measurable_pi_lambda
  intro i
  have hExt := exteriorSigma_le 0 m (-T) T
  have hSlope := (measurable_boundarySlope_exterior m T).mono hExt le_rfl
  have hIntercept := (measurable_boundaryIntercept_exterior m T).mono hExt le_rfl
  change Measurable (fun L : Ensemble => L i +
    (-boundarySlope m T L • ContinuousMap.id ℝ +
      ContinuousMap.const ℝ (-boundaryIntercept m T L)))
  exact (measurable_pi_apply i).add ((hSlope.neg.smul measurable_const).add
    (ContinuousMap.continuous_const'.measurable.comp hIntercept.neg))

theorem boundaryRecenter_apply (m : ℕ) (T : ℝ) (L : Ensemble) (i : ℕ) (t : ℝ) :
    boundaryRecenter m T L i t = L i t - boundarySlope m T L * t - boundaryIntercept m T L := by
  rw [boundaryRecenter, affineShift_apply]
  ring

theorem measurable_boundaryRecenter_eval_exterior (m i : ℕ) (T t : ℝ)
    (ht : ¬ (i ∈ Icc 0 m ∧ t ∈ Ioo (-T) T)) :
    Measurable[exteriorSigma 0 m (-T) T, inferInstance]
      (fun L : Ensemble => boundaryRecenter m T L i t) := by
  simp only [boundaryRecenter_apply]
  exact ((measurable_eval_exterior 0 m i (-T) T t (by simpa using ht)).sub
    ((measurable_boundarySlope_exterior m T).mul_const t)).sub
      (measurable_boundaryIntercept_exterior m T)

/-- Both endpoints of the last resampled curve are pinned exactly as in (20.5). -/
theorem boundaryRecenter_endpoints (m : ℕ) {T : ℝ} (hT : 0 < T) (L : Ensemble) :
    boundaryRecenter m T L m (-T) = airyReferenceHeight m (-T) ∧
      boundaryRecenter m T L m T = airyReferenceHeight m T := by
  constructor <;> rw [boundaryRecenter_apply, boundarySlope, boundaryIntercept]
  · rw [airyReferenceHeight_neg]
    field_simp [hT.ne']; ring
  · field_simp [hT.ne']; ring

theorem affineShift_boundaryRecenter (m : ℕ) (T : ℝ) (L : Ensemble) :
    affineShift (boundarySlope m T L) (boundaryIntercept m T L) (boundaryRecenter m T L) =
      L := by
  simp [boundaryRecenter, affineShift_comp]

theorem boundarySlope_affineShift (m : ℕ) {T : ℝ} (hT : 0 < T)
    (slope intercept : ℝ) (L : Ensemble) :
    boundarySlope m T (affineShift slope intercept L) = boundarySlope m T L + slope := by
  simp only [boundarySlope, affineShift_apply]
  field_simp [hT.ne']; ring

theorem boundaryIntercept_affineShift (m : ℕ) (T slope intercept : ℝ) (L : Ensemble) :
    boundaryIntercept m T (affineShift slope intercept L) =
      boundaryIntercept m T L + intercept := by
  simp only [boundaryIntercept, affineShift_apply]
  ring

/-- Removing the affine part is invariant under a common affine shift. -/
theorem boundaryRecenter_affineShift (m : ℕ) {T : ℝ} (hT : 0 < T)
    (slope intercept : ℝ) (L : Ensemble) :
    boundaryRecenter m T (affineShift slope intercept L) = boundaryRecenter m T L := by
  funext i
  ext t
  rw [boundaryRecenter_apply, boundaryRecenter_apply,
    boundarySlope_affineShift m hT, boundaryIntercept_affineShift, affineShift_apply]
  ring

/-- With the bottom rank pinned, every other endpoint error is a gap error. -/
theorem boundaryRecenter_endpoint_error (m i : ℕ) {T : ℝ} (hT : 0 < T)
    (L : Ensemble) (t : ℝ) (ht : t = -T ∨ t = T) :
    boundaryRecenter m T L i t - airyReferenceHeight i t =
      (L i t - L m t) - (airyReferenceHeight i t - airyReferenceHeight m t) := by
  obtain ⟨hLeft, hRight⟩ := boundaryRecenter_endpoints m hT L
  have hPin : boundaryRecenter m T L m t = airyReferenceHeight m t := by
    rcases ht with rfl | rfl
    · exact hLeft
    · exact hRight
  rw [boundaryRecenter_apply] at hPin ⊢
  linarith only [hPin]

/-- The exterior good-boundary event in §20.1. The paper's right endpoint
bound uses the same rank-dependent profile as the left endpoint bound. -/
def goodRecenteredBoundary (m : ℕ) (T : ℝ) (endpointError : ℕ → ℝ) (floorError : ℝ) :
    Set Ensemble :=
  {L | (∀ i : Fin (m + 1),
      |boundaryRecenter m T L i (-T) - airyReferenceHeight i (-T)| ≤ endpointError i ∧
      |boundaryRecenter m T L i T - airyReferenceHeight i T| ≤ endpointError i) ∧
    ∀ t ∈ Icc (-T) T,
      |boundaryRecenter m T L (m + 1) t - boundaryRecenter m T L m (-T)| ≤ floorError}

theorem measurableSet_goodRecenteredBoundary (m : ℕ) (T : ℝ)
    (endpointError : ℕ → ℝ) (floorError : ℝ) :
    MeasurableSet[exteriorSigma 0 m (-T) T]
      (goodRecenteredBoundary m T endpointError floorError) := by
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m (-T) T
  let endpoints : Set Ensemble := {L | ∀ i : Fin (m + 1),
    |boundaryRecenter m T L i (-T) - airyReferenceHeight i (-T)| ≤ endpointError i ∧
    |boundaryRecenter m T L i T - airyReferenceHeight i T| ≤ endpointError i}
  have hEndpoints : MeasurableSet endpoints := by
    simp only [endpoints, Set.setOf_forall, Set.setOf_and]
    apply MeasurableSet.iInter
    intro i
    have hLeft := measurable_boundaryRecenter_eval_exterior m i T (-T) (by simp)
    have hRight := measurable_boundaryRecenter_eval_exterior m i T T (by simp)
    exact (measurableSet_le (hLeft.sub_const _).abs measurable_const).inter
      (measurableSet_le (hRight.sub_const _).abs measurable_const)
  let I := Icc (-T) T
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense I
  letI : Countable D := hCount.to_subtype
  let score (L : Ensemble) (t : I) :=
    |boundaryRecenter m T L (m + 1) (t : ℝ) - boundaryRecenter m T L m (-T)|
  have hScore (t : I) : Measurable (fun L => score L t) := by
    have hFloor := measurable_boundaryRecenter_eval_exterior m (m + 1) T (t : ℝ) (by simp)
    have hPin := measurable_boundaryRecenter_eval_exterior m m T (-T) (by simp)
    exact (hFloor.sub hPin).abs
  have hFloor :
      {L | ∀ t : I, score L t ≤ floorError} =
        {L | ∀ t : D, score L t ≤ floorError} := by
    ext L
    constructor
    · exact fun h t => h t
    · intro h t
      have hClosed : IsClosed {t : I | score L t ≤ floorError} := by
        apply isClosed_le _ continuous_const
        exact (((boundaryRecenter m T L (m + 1)).continuous.comp
          continuous_subtype_val).sub continuous_const).abs
      have hAll := closure_minimal (fun t ht => h ⟨t, ht⟩) hClosed
      rw [hDense.closure_eq] at hAll
      exact hAll (mem_univ t)
  have hE : goodRecenteredBoundary m T endpointError floorError =
      endpoints ∩ {L | ∀ t : I, score L t ≤ floorError} := by
    ext L
    simp only [goodRecenteredBoundary, mem_setOf_eq, mem_inter_iff, endpoints,
      score, Subtype.forall]
    rfl
  rw [hE, hFloor]
  exact hEndpoints.inter (by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun t => measurableSet_le (hScore t) measurable_const)

/-- The conditional law of the recentered top block is the avoiding bridge
law with its recentered entrance, exit and floor data, as used after (20.5). -/
theorem conditional_boundaryRecenter {d : ℝ} {μ : Measure Ensemble} [IsFiniteMeasure μ]
    (hGibbs : HasBrownianGibbs d μ) (m : ℕ) {T : ℝ} (hT : 0 < T)
    {F : Set (Block m)} (hF : MeasurableSet F) :
    Measurable[exteriorSigma 0 m (-T) T, inferInstance]
      (fun L => avoidanceBlockMeasure d (-T) T 0 m (boundaryRecenter m T L) F) ∧
      ∀ E : Set Ensemble, MeasurableSet[exteriorSigma 0 m (-T) T] E →
        μ (E ∩ (fun L => extractBlock (-T) T 0 m (boundaryRecenter m T L)) ⁻¹' F) =
          ∫⁻ L in E, avoidanceBlockMeasure d (-T) T 0 m (boundaryRecenter m T L) F ∂μ :=
  hGibbs.conditional_affineShift ((neg_lt_zero.mpr hT).trans hT) 0 m
    (measurable_boundarySlope_exterior m T).neg (measurable_boundaryIntercept_exterior m T).neg hF

end

end AggarwalHuang
