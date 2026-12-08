import SixVertexJams.ArcticCornerShape
import SixVertexJams.ArcticEdgeConvergence
import SixVertexJams.AiryTracyWidom

/-!
# The corner reflections and the one-point corollary
-/

namespace SixVertexJams.ArcticCorner

open Set Filter MeasureTheory Spectral Probe WindowLowerTail LineEnsemble
open scoped Topology

noncomputable section

theorem probabilityMeasure_reflection (corner : ArcticCorner) (P : Parameters) (N : ℕ) :
    (Configuration.probabilityMeasure P.weights N).map (corner.reflection N) =
      Configuration.probabilityMeasure (corner.parameters P).weights N := by
  apply Measure.ext_of_singleton
  intro σ
  let e := corner.reflection N
  have hm : Measurable e := measurable_of_countable _
  have hs : e ⁻¹' {σ} = {e.symm σ} := by
    ext τ
    exact e.apply_eq_iff_eq_symm_apply
  change ((Configuration.probabilityMeasure P.weights N).map e) {σ} = _
  rw [Measure.map_apply hm (measurableSet_singleton _), hs,
    Configuration.probabilityMeasure_singleton, Configuration.probabilityMeasure_singleton]
  have h := probability_reflection corner P (e.symm σ)
  change Configuration.probability (corner.parameters P).weights (e (e.symm σ)) =
    Configuration.probability P.weights (e.symm σ) at h
  rw [Equiv.apply_symm_apply] at h
  rw [h]

/-- Taking the indicated corner as the origin and orientation of the level
lines, with the two swapped-weight cases from (1.2). -/
def ensembleLaw (corner : ArcticCorner) (P : Parameters) (n : ℕ) (u : ℝ) :
    ProbabilityMeasure Ensemble :=
  ⟨(Configuration.probabilityMeasure P.weights (n + 1)).map
      (fun σ => arcticEnsemble (corner.parameters P) (corner.reflection (n + 1) σ) u),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

theorem ensembleLaw_eq_oriented (corner : ArcticCorner) (P : Parameters) (n : ℕ) (u : ℝ) :
    corner.ensembleLaw P n u = arcticEnsembleLaw (corner.parameters P) n u := by
  apply Subtype.ext
  let e := corner.reflection (n + 1)
  let F (σ : Configuration (n + 1)) := arcticEnsemble (corner.parameters P) σ u
  have hF : Measurable F := measurable_of_countable _
  have he : Measurable e := measurable_of_countable _
  change (Configuration.probabilityMeasure P.weights (n + 1)).map (F ∘ e) =
    (Configuration.probabilityMeasure (corner.parameters P).weights (n + 1)).map F
  rw [← Measure.map_map hF he, probabilityMeasure_reflection corner P (n + 1)]

end

end SixVertexJams.ArcticCorner

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory Spectral Probe WindowLowerTail
open scoped Topology

noncomputable section

/-- The centered, fluctuation-scaled row variable in Corollary 1.4. -/
def normalizedArcticRow (P : Parameters) {n : ℕ} (σ : Configuration (n + 1)) (u : ℝ) (s : ℕ) : ℝ :=
  ((outerPosition σ s : ℝ) - (n + 1 : ℝ) * arcticGraph P ((s : ℝ) / (n + 1 : ℝ))) /
    probeVerticalScale P n u

theorem normalizedArcticRow_eq_ensemble_topAtZero (P : Parameters) {n s : ℕ}
    (hs : s ≤ n + 1) (σ : Configuration (n + 1)) {u : ℝ} (hu : 0 < u)
    (hY : curveHeightAtTilt P u = (s : ℝ) / (n + 1 : ℝ)) :
    normalizedArcticRow P σ u s = arcticEnsemble P σ u 0 0 := by
  have hCenter : probeRowCenter P n u = (s : ℝ) := by
    have hN : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [probeRowCenter, Nat.cast_add, Nat.cast_one, hY]
    field_simp
  have hAt := arcticEnsemble_grid P σ 0 hu hs
  simp only [probeGridTime, hCenter, sub_self, zero_div, rankPosition_zero_rank, mul_zero, sub_zero] at hAt
  unfold normalizedArcticRow
  rw [← hY, arcticGraph_curveHeightAtTilt P hu, hAt]

def normalizedArcticRowLaw (P : Parameters) (n : ℕ) (u : ℝ) (s : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(Configuration.probabilityMeasure P.weights (n + 1)).map (fun σ => normalizedArcticRow P σ u s),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- The one-point implication from the ensemble limit to Corollary 1.4. -/
theorem tendsto_normalizedArcticRowLaw_of_ensemble (P : Parameters) (u : ℕ → ℝ) (s : ℕ → ℕ)
    (hU : ∀ᶠ n in atTop, 0 < u n) (hS : ∀ᶠ n in atTop, s n ≤ n + 1)
    (hY : ∀ᶠ n in atTop, curveHeightAtTilt P (u n) = (s n : ℝ) / (n + 1 : ℝ))
    (A : ProbabilityMeasure Ensemble)
    (h : Tendsto (fun n => arcticEnsembleLaw P n (u n)) atTop
      (𝓝 (A.map measurable_parabolicAiry.aemeasurable))) :
    Tendsto (fun n => normalizedArcticRowLaw P n (u n) (s n)) atTop
      (𝓝 (A.map (measurable_eval 0 0).aemeasurable)) := by
  let E (L : Ensemble) := L 0 0
  have hE : Continuous E := (continuous_eval_const 0).comp (continuous_apply 0)
  have hL := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hE
  have hLim : ((A.map measurable_parabolicAiry.aemeasurable).map hE.measurable.aemeasurable) =
      A.map (measurable_eval 0 0).aemeasurable := by
    apply Subtype.ext
    change ((A : Measure Ensemble).map parabolicAiry).map E = (A : Measure Ensemble).map E
    rw [Measure.map_map hE.measurable measurable_parabolicAiry]
    congr 1
    funext L
    simp [E, parabolicAiry, parabolaPath, Function.comp_apply]
  rw [hLim] at hL
  refine hL.congr' ?_
  filter_upwards [hU, hS, hY] with n hu hs hy
  apply Subtype.ext
  let F (σ : Configuration (n + 1)) := arcticEnsemble P σ (u n)
  have hF : Measurable F := measurable_of_countable _
  change ((Configuration.probabilityMeasure P.weights (n + 1)).map F).map E = _
  rw [Measure.map_map hE.measurable hF]
  congr 1
  funext σ
  exact (normalizedArcticRow_eq_ensemble_topAtZero P hs σ hu hy).symm

theorem topAtZero_CDF_eq_tracyWidom (A : ProbabilityMeasure Ensemble)
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble)) (s : ℝ) :
    (A.map (measurable_eval 0 0).aemeasurable : Measure ℝ).real (Iic s) = Airy.tracyWidomGUECDF s := by
  change ((A : Measure Ensemble).map (fun L : Ensemble => L 0 0)).real (Iic s) = _
  rw [Measure.real, Measure.map_apply (measurable_eval 0 0) measurableSet_Iic, ← Measure.real]
  exact Airy.probability_top_le_eq_tracyWidomGUECDF hA 0 s

end

end SixVertexJams.LineEnsemble
