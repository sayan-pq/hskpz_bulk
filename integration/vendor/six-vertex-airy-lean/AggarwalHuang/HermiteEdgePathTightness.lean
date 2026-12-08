import AggarwalHuang.HermiteEdgePaths
import AggarwalHuang.UniformDyadicTail
import AggarwalHuang.GlobalPathCompactness
import SixVertexJams.TightProbabilityLaws

/-!
# Tightness of the finite Hermite ensembles on the full real line
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams LineEnsemble Brownian Dyson
open scoped ENNReal Topology

noncomputable section

def pathHolderFailure (R C : ℝ) : Set Probe.ContinuousPath :=
  {f | ∃ s ∈ Icc (-R) R, ∃ t ∈ Icc (-R) R,
      C*|t-s|^(4/11:ℝ) < |f t-f s|}

theorem isOpen_pathHolderFailure (R C : ℝ) : IsOpen (pathHolderFailure R C) := by
  have hF : pathHolderFailure R C = ⋃ s : Icc (-R) R, ⋃ t : Icc (-R) R,
      {f : Probe.ContinuousPath | C*|(t:ℝ)-(s:ℝ)|^(4/11:ℝ) < |f t-f s|} := by
    ext f
    simp only [pathHolderFailure,mem_setOf_eq,mem_iUnion,Subtype.exists]
    constructor <;> rintro ⟨s,hs,t,ht,h⟩ <;> exact ⟨s,hs,t,ht,h⟩
  rw [hF]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt continuous_const
    (continuous_abs.comp ((continuous_eval_const _).sub (continuous_eval_const _)))

theorem softEdgeCurveLaw_holder_tail (n j : ℕ) {R Q : ℝ} (hR : 0 < R) (hQ : 0 < Q) :
    (softEdgeCurveLaw n j : Measure Probe.ContinuousPath) (pathHolderFailure R (18*Q)) ≤
      ENNReal.ofReal ((((2*R)^4*hermiteEdgeEighthMomentConstant)/
          (Q*(2*R)^(4/11:ℝ))^8)/(1-dyadicFourEleventhsRatio)) := by
  let T (x : ℝ) := (2*R)*x-R
  let X (p : BridgeFamily n) (x : ℝ) := softEdgeCurve n j p (T x)
  let C := (2*R)^4*hermiteEdgeEighthMomentConstant
  let A := Q*(2*R)^(4/11:ℝ)
  have hA : 0 < A := mul_pos hQ (Real.rpow_pos_of_pos (by positivity) _)
  have hC : 0 ≤ C := mul_nonneg (by positivity) hermiteEdgeEighthMomentConstant_nonneg
  have hX (p : BridgeFamily n) : Continuous (X p) :=
    (softEdgeCurve n j p).continuous.comp (by unfold T; fun_prop)
  have hM (s t : ℝ) : Integrable (fun p => (X p t-X p s)^8) (hermitianBridgeFamilyMeasure n) ∧
      (∫ p, (X p t-X p s)^8 ∂hermitianBridgeFamilyMeasure n) ≤ C*|t-s|^4 := by
    have h := integral_softEdgeTopRank_sub_eighth n (j+1) ⟨j,Nat.lt_succ_self j⟩ (T s) (T t)
    refine ⟨h.1,h.2.trans_eq ?_⟩
    have hD : |T t-T s| = (2*R)*|t-s| := by
      rw [show T t-T s = (2*R)*(t-s) by unfold T; ring,abs_mul,abs_of_nonneg (by positivity)]
    rw [hD,mul_pow]
    unfold C
    ring
  have hSub : softEdgeCurve n j ⁻¹' pathHolderFailure R (18*Q) ⊆
      {p | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, 18*A*|t-s|^(4/11:ℝ) < |X p t-X p s|} := by
    rintro p ⟨s,hs,t,ht,h⟩
    let U (x : ℝ) := (x+R)/(2*R)
    have hU (x : ℝ) (hx : x ∈ Icc (-R) R) : U x ∈ Icc (0:ℝ) 1 := by
      exact ⟨div_nonneg (by linarith only [hx.1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith only [hx.2])⟩
    have hTU (x : ℝ) : T (U x) = x := by unfold T U; field_simp; ring
    refine ⟨U s,hU s hs,U t,hU t ht,?_⟩
    have hD : |t-s| = (2*R)*|U t-U s| := by
      rw [show t-s = (2*R)*(U t-U s) by unfold U; field_simp; ring,
        abs_mul,abs_of_nonneg (by positivity)]
    have hf : |X p (U t)-X p (U s)| = |softEdgeCurve n j p t-softEdgeCurve n j p s| := by
      simp only [X,hTU]
    rw [hf]
    change 18*Q*|t-s|^(4/11:ℝ) < _ at h
    rw [hD,Real.mul_rpow (by positivity) (abs_nonneg _)] at h
    rwa [show 18*A*|U t-U s|^(4/11:ℝ) =
      18*Q*((2*R)^(4/11:ℝ)*|U t-U s|^(4/11:ℝ)) by unfold A; ring]
  rw [softEdgeCurveLaw,MeasureTheory.ProbabilityMeasure.map_apply'
    (hermitianBridgeFamilyLaw n) (continuous_softEdgeCurve n j).measurable.aemeasurable
    (isOpen_pathHolderFailure _ _).measurableSet]
  exact (measure_mono hSub).trans (measure_holder_fourElevenths_failure_le_of_eighth
    (hermitianBridgeFamilyMeasure n) hX hC hA hM)

theorem exists_uniform_softEdgeCurveLaw_holder_tail (j r : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ n, (softEdgeCurveLaw n j : Measure Probe.ContinuousPath)
      (pathHolderFailure r C) ≤ ε := by
  by_cases he : ε = ∞
  · exact ⟨0, le_rfl, fun _ => he ▸ le_top⟩
  by_cases hr : r = 0
  · refine ⟨0,le_rfl,fun n => ?_⟩
    have hE : pathHolderFailure (r:ℝ) 0 = ∅ := by simp [hr,pathHolderFailure]
    simp [hE]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  let Z := ((2*(r:ℝ))^4*hermiteEdgeEighthMomentConstant)
  let A := (2*(r:ℝ))^(4/11:ℝ)
  let D := 1-dyadicFourEleventhsRatio
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hD : 0 < D := sub_pos.mpr dyadicFourEleventhsRatio_lt_one
  have hLim : Tendsto (fun Q : ℝ => (Z/(Q*A)^8)/D) atTop (𝓝 0) := by
    have hP := (tendsto_pow_atTop (α := ℝ) (n := 8) (by decide)).comp
      (tendsto_id.atTop_mul_const hA)
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, Function.comp_def, Pi.inv_apply, id_eq] using
      (hP.inv_tendsto_atTop.const_mul Z).div_const D
  obtain ⟨Q,hQ,hLimQ⟩ := (((eventually_gt_atTop (0:ℝ)).and
    (hLim.eventually_lt_const (ENNReal.toReal_pos hε.ne' he))).exists)
  refine ⟨18*Q,by positivity,fun n => (softEdgeCurveLaw_holder_tail n j hr' hQ).trans ?_⟩
  exact ENNReal.ofReal_le_iff_le_toReal he |>.2 hLimQ.le

theorem exists_uniform_softEdgeCurveLaw_height_tail (j : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ n, (softEdgeCurveLaw n j : Measure Probe.ContinuousPath)
      {f | B < |f 0|} ≤ ε := by
  let V (n : ℕ) := (softEdgeTopRankLaw n 0 (j+1) : Measure (Fin (j+1) → ℝ))
  let F (x : Fin (j+1) → ℝ) := x ⟨j,Nat.lt_succ_self j⟩
  have hF : Continuous F := continuous_apply _
  obtain ⟨K,hK,hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_softEdgeTopRankLaw 0 (j+1)) ε hε
  obtain ⟨B,hB⟩ := (hK.image (continuous_abs.comp hF)).bddAbove
  refine ⟨B,fun n => ?_⟩
  let E : Set ℝ := {x | B < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hPre : {f : Probe.ContinuousPath | B < |f 0|} = (fun f => f 0) ⁻¹' E := rfl
  rw [hPre,← Measure.map_apply (continuous_eval_const 0).measurable hE,
    map_softEdgeCurveLaw_eval,Measure.map_apply hF.measurable hE]
  have hSub : F ⁻¹' E ⊆ Kᶜ := fun x hx h =>
    (not_lt_of_ge (hB (mem_image_of_mem _ h))) hx
  exact (measure_mono (μ := V n) hSub).trans (hKμ _ (mem_range_self n))

theorem isTightMeasureSet_softEdgeCurveLaw (j : ℕ) :
    IsTightMeasureSet (Set.range fun n => (softEdgeCurveLaw n j : Measure Probe.ContinuousPath)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨e,he,hSum⟩ := exists_positive_tsum_le hε
  obtain ⟨B,hB⟩ := exists_uniform_softEdgeCurveLaw_height_tail j (he 0)
  choose C _ hC using fun r : ℕ => exists_uniform_softEdgeCurveLaw_holder_tail j r (he (r+1))
  let K : Set Probe.ContinuousPath := {f | localHolderConstraints B (4/11:ℝ) C f}
  refine ⟨K,isCompact_localHolderConstraints B (by norm_num) C,?_⟩
  rintro _ ⟨n,rfl⟩
  have hK : Kᶜ = {f : Probe.ContinuousPath | B < |f 0|} ∪
      ⋃ r : ℕ, pathHolderFailure r (C r) := by
    ext f
    simp only [K,localHolderConstraints,mem_compl_iff,mem_setOf_eq,not_and_or,not_forall,
      not_le,mem_union,mem_iUnion,pathHolderFailure]
    aesop
  rw [hK]
  refine (measure_union_le _ _).trans (le_trans (add_le_add (hB n)
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun r => hC r n))) ?_)
  rwa [← tsum_eq_zero_add' ENNReal.summable]

/-- The finite Hermite edge ensembles are tight in the full product
of spaces of continuous paths with the local uniform topology. -/
theorem isTightMeasureSet_softEdgeEnsembleLaw :
    IsTightMeasureSet (Set.range fun n => (softEdgeEnsembleLaw n : Measure Ensemble)) := by
  apply LineEnsemble.isTightMeasureSet_arcticEnsemble_of_rank
  intro j
  simp_rw [map_softEdgeEnsembleLaw_curve]
  exact isTightMeasureSet_softEdgeCurveLaw j

/-- A continuous-path subsequential limit exists before any
identification with the Airy law. -/
theorem exists_softEdgeEnsembleLaw_weakSubsequence :
    ∃ A : ProbabilityMeasure Ensemble, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A) :=
  exists_weakSubsequence_of_tight softEdgeEnsembleLaw isTightMeasureSet_softEdgeEnsembleLaw

end

end AggarwalHuang
