import SixVertexJams.ArcticEnsembleTightness
import SixVertexJams.IceArcticEllipse
import SixVertexJams.AiryUniqueness

/-!
# Construction of the Airy law from the characterization theorem
-/

namespace SixVertexJams.Airy

open Set Filter MeasureTheory LineEnsemble WindowLowerTail Probe Brownian
open scoped Topology ENNReal

noncomputable section

/-- A subsequential six-vertex law supplies the Gibbs ensemble to
which the Aggarwal–Huang characterization applies. -/
private theorem exists_classified_subsequence :
    ∃ (μ A : ProbabilityMeasure Ensemble) (C : ProbabilityMeasure ℝ),
      IsStationaryAiryLaw (A : Measure Ensemble) ∧
      (μ : Measure Ensemble) = ((A : Measure Ensemble).prod (C : Measure ℝ)).map parabolicAiryShift ∧
      ∀ r > 0, (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
        ∂(topMarginal μ : Measure ContinuousPath)) = 1 := by
  let P := IcePoint.parameters
  let u : ℝ := 1
  have hu : 0 < u := one_pos
  let L (n : ℕ) := arcticEnsembleLaw P n u
  have hT := arcticEnsembleLaw_isTight_of_tilt_tendsto P tendsto_id (fun _ : ℕ => hu) hu tendsto_const_nhds
  obtain ⟨μ, J, hJ, hμ⟩ := exists_weakSubsequence_of_tight L hT
  have hG := (arcticEnsembleLimit_ordered_Gibbs_of_tilt_tendsto P hJ.tendsto_atTop
    (fun _ => hu) hu tendsto_const_nhds hμ).2
  obtain ⟨A, hA, C, hC⟩ := arcticEnsembleLimit_exists_parabolicAiryShift P hJ.tendsto_atTop
    hu tendsto_const_nhds hμ hG
  exact ⟨μ, A, C, hA, hC, fun r hr => arcticEnsembleLimit_probe_expectation P hJ.tendsto_atTop
    (fun _ => hu) hu tendsto_const_nhds hr hμ⟩

theorem exists_stationaryAiryLaw :
    ∃ A : ProbabilityMeasure Ensemble, IsStationaryAiryLaw (A : Measure Ensemble) := by
  obtain ⟨_, A, _, hA, _, _⟩ := exists_classified_subsequence
  exact ⟨A, hA⟩

/-- The moment is finite before the value of the probe expectation
is evaluated. This uses positivity of the independent shift's weight. -/
theorem lintegral_stationaryAiryProbe_lt_top {A : ProbabilityMeasure Ensemble}
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) {r : ℝ} (hr : 0 < r) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
      ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) < ∞ := by
  obtain ⟨μ, A', C, hA', hShift, hProbe⟩ := exists_classified_subsequence
  rw [stationaryAiryLaw_unique hA hA']
  have h := hProbe r hr
  change (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
    ∂((μ : Measure Ensemble).map (fun L : Ensemble => L 0))) = 1 at h
  rw [hShift, map_top_parabolicAiryShift, lintegral_continuumProbe_shiftedPath] at h
  let F (c : ℝ) := ENNReal.ofReal (Real.exp (r * c))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id).exp
  have hPos : 0 < ∫⁻ c, F c ∂(C : Measure ℝ) := by
    rw [lintegral_pos_iff_support hF]
    have hs : Function.support F = univ := by
      ext c
      simp [F, Real.exp_pos]
    rw [hs, measure_univ]
    exact zero_lt_one
  apply lt_top_iff_ne_top.mpr
  intro hTop
  rw [hTop, ENNReal.top_mul hPos.ne'] at h
  exact ENNReal.top_ne_one h

theorem lintegral_stationaryAiryProbeSup_lt_top {A : ProbabilityMeasure Ensemble}
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z, continuumProbeSup r z.1 z.2
      ∂(((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath)).prod
        twoSidedBrownianMeasure)) < ∞ := by
  let ν := (A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath)
  have h := lintegral_stationaryAiryProbe_lt_top hA hr
  have hF := measurable_continuumProbeSup r
  have hM : Measurable (fun f => ∫⁻ B, continuumProbeSup r f B ∂twoSidedBrownianMeasure) :=
    hF.lintegral_prod_right
  change (∫⁻ f, ENNReal.ofReal (Real.exp (-r ^ 3 / 3)) *
    (∫⁻ B, continuumProbeSup r f B ∂twoSidedBrownianMeasure) ∂ν) < ∞ at h
  rw [lintegral_const_mul _ hM, ← lintegral_prod _ hF.aemeasurable] at h
  apply lt_top_iff_ne_top.mpr
  intro hTop
  rw [hTop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at h
  exact (lt_irrefl ∞) h

end

end SixVertexJams.Airy
