import SixVertexJams.AggarwalHuang
import SixVertexJams.BrownianGibbsScaling
import SixVertexJams.ProbeShiftRigidity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Applying the characterization at the manuscript's diffusion

The characterized diffusion-one ensemble is scaled back to diffusion two.
The vertical shift is represented by an independent coordinate.
-/

namespace SixVertexJams.LineEnsemble

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

def HasTightCenteredTop (μ : Measure Ensemble) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : ℝ, μ.real {L | M < |L 0 t + t ^ 2|} ≤ ε

/-- Pointwise tail bounds with a common height threshold pass to a weak limit. -/
theorem HasTightCenteredTop.of_weak {μs : ℕ → ProbabilityMeasure Ensemble}
    {μ : ProbabilityMeasure Ensemble} (hμ : Tendsto μs atTop (𝓝 μ))
    (hBound : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : ℝ, ∀ᶠ n in atTop,
      (μs n : Measure Ensemble).real {L | M < |L 0 t + t ^ 2|} ≤ ε) :
    HasTightCenteredTop (μ : Measure Ensemble) := by
  intro ε hε
  obtain ⟨M, hM⟩ := hBound ε hε
  refine ⟨M, ?_⟩
  intro t
  let G : Set Ensemble := {L | M < |L 0 t + t ^ 2|}
  have hEval : Continuous (fun L : Ensemble => L 0 t) :=
    (continuous_eval_const t).comp (continuous_apply 0)
  have hOpen : IsOpen G := isOpen_lt continuous_const (hEval.add continuous_const).abs
  have hLe : ∀ᶠ n in atTop, (μs n : Measure Ensemble) G ≤ ENNReal.ofReal ε :=
    (hM t).mono fun n hn => by
      have h := ENNReal.ofReal_le_ofReal hn
      simpa only [G, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  have hL := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hOpen
  have h := hL.trans (liminf_le_of_frequently_le' hLe.frequently)
  unfold Measure.real
  rw [← ENNReal.toReal_ofReal hε.le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

theorem HasTightCenteredTop.standardize {μ : Measure Ensemble} (h : HasTightCenteredTop μ) :
    HasTightParabola (μ.map (verticalScale (Real.sqrt 2)⁻¹)) := by
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  let c := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨M / c, fun t => ?_⟩
  let G : Set Ensemble := {L | M / c < |L 0 t + t ^ 2 / c|}
  have hEval : Continuous (fun L : Ensemble => L 0 t + t ^ 2 / c) :=
    ((continuous_eval_const t).comp (continuous_apply 0)).add continuous_const
  have hG : MeasurableSet G := (isOpen_lt continuous_const hEval.abs).measurableSet
  have hPre : verticalScale c⁻¹ ⁻¹' G = {L | M < |L 0 t + t ^ 2|} := by
    ext L
    simp only [G, Set.mem_preimage, Set.mem_setOf_eq, verticalScale, ContinuousMap.smul_apply,
      smul_eq_mul]
    rw [inv_mul_eq_div, ← add_div, abs_div, abs_of_pos hc, div_lt_div_iff_of_pos_right hc]
  change (μ.map (verticalScale c⁻¹)).real G ≤ ε
  rw [Measure.real, Measure.map_apply (measurable_verticalScale _) hG, hPre, ← Measure.real]
  exact hM t

def parabolicAiry (L : Ensemble) : Ensemble := fun i => L i - parabolaPath

theorem measurable_parabolicAiry : Measurable parabolicAiry := by
  apply measurable_pi_lambda
  exact fun i => (measurable_pi_apply i).sub measurable_const

def parabolicAiryShift (z : Ensemble × ℝ) : Ensemble :=
  fun i => z.1 i - parabolaPath + ContinuousMap.const ℝ z.2

theorem measurable_parabolicAiryShift : Measurable parabolicAiryShift := by
  apply measurable_pi_lambda
  intro i
  exact (((measurable_pi_apply i).comp measurable_fst).sub measurable_const).add
    (ContinuousMap.continuous_const'.measurable.comp measurable_snd)

/-- Proposition 6.7 once a candidate limit has the diffusion-two Gibbs
property and the uniform one-point tightness of the centered top curve. -/
theorem exists_parabolicAiryShift_of_gibbs (μ : ProbabilityMeasure Ensemble)
    (hG : HasBrownianGibbs 2 (μ : Measure Ensemble))
    (hT : HasTightCenteredTop (μ : Measure Ensemble)) :
    ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
      ∃ C : ProbabilityMeasure ℝ, (μ : Measure Ensemble) =
        ((A : Measure Ensemble).prod (C : Measure ℝ)).map parabolicAiryShift := by
  let c := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  let μ' := μ.map (verticalScale c⁻¹)
  obtain ⟨A, hA, C, hC⟩ := aggarwalHuang_characterization μ'
    hG.standardize_diffusion_two hT.standardize
  have hMul : Measurable (fun u : ℝ => c * u) := measurable_const.mul measurable_id
  let D := C.map (fun u : ℝ => c * u)
  refine ⟨A, hA, D, ?_⟩
  have hμ : ((μ' : Measure Ensemble).map (verticalScale c)) = (μ : Measure Ensemble) := by
    change (((μ : Measure Ensemble).map (verticalScale c⁻¹)).map (verticalScale c)) = _
    rw [Measure.map_map (measurable_verticalScale _) (measurable_verticalScale _)]
    have he : verticalScale c ∘ verticalScale c⁻¹ = id := by
      funext L i
      simp [verticalScale, smul_smul, hc.ne']
    rw [he, Measure.map_id]
  rw [← hμ, hC, Measure.map_map (measurable_verticalScale _) measurable_scaledParabolicAiryShift]
  change _ = (((A : Measure Ensemble).prod ((C : Measure ℝ).map (fun u : ℝ => c * u))).map
    parabolicAiryShift)
  have hProd : (A : Measure Ensemble).prod ((C : Measure ℝ).map (fun u : ℝ => c * u)) =
      ((A : Measure Ensemble).prod (C : Measure ℝ)).map (Prod.map id fun u => c * u) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map (A : Measure Ensemble)
      (C : Measure ℝ) (measurable_id (α := Ensemble)) hMul)
  rw [hProd,
    Measure.map_map measurable_parabolicAiryShift (measurable_id.prodMap hMul)]
  congr 1
  funext z i
  simp only [Function.comp_apply, verticalScale, scaledParabolicAiryShift, parabolicAiryShift,
    Prod.map_fst, Prod.map_snd, id_eq, smul_add, smul_smul]
  rw [show c = Real.sqrt 2 from rfl, mul_inv_cancel₀ hc.ne', one_smul]
  congr 1

theorem map_top_parabolicAiryShift (A : Measure Ensemble) [SFinite A]
    (C : Measure ℝ) [SFinite C] :
    (((A.prod C).map parabolicAiryShift).map (fun L : Ensemble => L 0)) =
      ((A.map (fun L : Ensemble => L 0 - parabolaPath)).prod C).map Probe.shiftedPath := by
  have hTop : Measurable (fun L : Ensemble => L 0 - parabolaPath) :=
    (measurable_pi_apply 0).sub measurable_const
  have hProd : (A.map (fun L : Ensemble => L 0 - parabolaPath)).prod C =
      (A.prod C).map (Prod.map (fun L : Ensemble => L 0 - parabolaPath) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map A C hTop (measurable_id (α := ℝ))
  rw [Measure.map_map (measurable_pi_apply 0) measurable_parabolicAiryShift,
    hProd,
    Measure.map_map Probe.measurable_shiftedPath (hTop.prodMap measurable_id)]
  rfl

/-- Once the two expectations are established on the candidate and on the
Airy law, the characterized ensemble has the unshifted law. -/
theorem eq_parabolicAiry_of_probe_expectations
    (noise : Measure Probe.ContinuousPath) [SFinite noise]
    (μ A : ProbabilityMeasure Ensemble) (C : ProbabilityMeasure ℝ)
    (h : (μ : Measure Ensemble) = ((A : Measure Ensemble).prod (C : Measure ℝ)).map parabolicAiryShift)
    (hA : ∀ r ∈ ({1, 2} : Set ℝ),
      (∫⁻ f, Probe.continuumProbe noise r f
        ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) = 1)
    (hμ : ∀ r ∈ ({1, 2} : Set ℝ),
      (∫⁻ f, Probe.continuumProbe noise r f ∂((μ : Measure Ensemble).map (fun L : Ensemble => L 0))) = 1) :
    (μ : Measure Ensemble) = (A : Measure Ensemble).map parabolicAiry := by
  simp_rw [h, map_top_parabolicAiryShift] at hμ
  have hDirac := Probe.independent_shift_eq_dirac_of_probe_expectations noise
    ((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath)) (C : Measure ℝ)
    (hA 1 (by simp)) (hA 2 (by simp)) (hμ 1 (by simp)) (hμ 2 (by simp))
  rw [h, hDirac, Measure.prod_dirac,
    Measure.map_map measurable_parabolicAiryShift measurable_prodMk_right]
  congr 1
  funext L i
  simp [parabolicAiry, parabolicAiryShift]

end

end SixVertexJams.LineEnsemble
