import SixVertexJams.BrownianGibbs
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory Filter Brownian
open scoped Topology ENNReal

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Multiply every height of a line ensemble by the same factor. -/
def verticalScale (c : ℝ) (L : Ensemble) : Ensemble := fun i => c • L i

def verticalScaleBlock (c : ℝ) {m : ℕ} (Z : Block m) : Block m := fun i => c • Z i

theorem measurable_verticalScale (c : ℝ) : Measurable (verticalScale c) := by
  apply measurable_pi_lambda
  intro i
  exact (continuous_id.const_smul c : Continuous (fun f : Probe.ContinuousPath => c • f)).measurable.comp
    (measurable_pi_apply i)

theorem measurable_verticalScaleBlock (c : ℝ) (m : ℕ) : Measurable (@verticalScaleBlock c m) := by
  apply measurable_pi_lambda
  intro i
  exact (continuous_id.const_smul c : Continuous (fun f : UnitPath => c • f)).measurable.comp
    (measurable_pi_apply i)

theorem measurable_verticalScale_exterior (c : ℝ) (a b : ℝ) (k m : ℕ) :
    Measurable[exteriorSigma k m a b, exteriorSigma k m a b] (verticalScale c) := by
  rw [measurable_iff_comap_le]
  unfold exteriorSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun i => iSup_le fun t => iSup_le fun ht => ?_
  apply le_trans _ (le_iSup_of_le i (le_iSup_of_le t (le_iSup _ ht)))
  have h : Measurable (fun y : ℝ => c * y) := (continuous_const.mul continuous_id).measurable
  change (inferInstance : MeasurableSpace ℝ).comap ((fun y : ℝ => c * y) ∘ (fun L : Ensemble => L i t)) ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h.comap_le

@[simp] theorem verticalScale_mul (c d : ℝ) (L : Ensemble) :
    verticalScale c (verticalScale d L) = verticalScale (c * d) L := by
  funext i
  exact smul_smul c d (L i)

@[simp] theorem verticalScale_one (L : Ensemble) : verticalScale 1 L = L := by
  funext i
  exact one_smul ℝ (L i)

/-- Positive vertical scaling is a measurable equivalence of ensembles. -/
def verticalScaleEquiv (c : ℝ) (hc : c ≠ 0) : Ensemble ≃ᵐ Ensemble where
  toFun := verticalScale c
  invFun := verticalScale c⁻¹
  left_inv := by intro L; simp [inv_mul_cancel₀ hc]
  right_inv := by intro L; simp [mul_inv_cancel₀ hc]
  measurable_toFun := measurable_verticalScale c
  measurable_invFun := measurable_verticalScale c⁻¹

private theorem unitChord_mul (c x y : ℝ) : unitChord (c * x) (c * y) = c • unitChord x y := by
  apply ContinuousMap.ext
  intro t
  simp only [unitChord_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem extractBlock_verticalScale (c a b : ℝ) (k m : ℕ) (L : Ensemble) :
    extractBlock a b k m (verticalScale c L) = verticalScaleBlock c (extractBlock a b k m L) := by
  funext i
  rfl

theorem acceptsBlock_verticalScale_iff {c : ℝ} (hc : 0 < c) (a b : ℝ) (k m : ℕ) (L : Ensemble)
    (Z : Block m) :
    AcceptsBlock a b k m (verticalScale c L) (verticalScaleBlock c Z) ↔
      AcceptsBlock a b k m L Z := by
  simp only [AcceptsBlock, verticalScale, verticalScaleBlock, ContinuousMap.smul_apply, smul_eq_mul,
    mul_lt_mul_iff_right₀ hc]

private theorem affineBridgeBlock_verticalScale {c : ℝ} (hc : 0 < c)
    (d a b : ℝ) (k m : ℕ) (L : Ensemble) (Z : Block m) :
    affineBridgeBlock (c ^ 2 * d) a b k m (verticalScale c L) Z =
      verticalScaleBlock c (affineBridgeBlock d a b k m L Z) := by
  have hS : Real.sqrt (c ^ 2 * d * (b - a)) = c * Real.sqrt (d * (b - a)) := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  funext i
  change unitChord (c * L (k + i) a) (c * L (k + i) b) +
      Real.sqrt (c ^ 2 * d * (b - a)) • Z i =
    c • (unitChord (L (k + i) a) (L (k + i) b) + Real.sqrt (d * (b - a)) • Z i)
  rw [unitChord_mul, hS, smul_add, smul_smul]

theorem blockBridgeMeasure_verticalScale {c : ℝ} (hc : 0 < c)
    (d a b : ℝ) (k m : ℕ) (L : Ensemble) :
    blockBridgeMeasure (c ^ 2 * d) a b k m (verticalScale c L) =
      (blockBridgeMeasure d a b k m L).map (verticalScaleBlock c) := by
  unfold blockBridgeMeasure
  rw [Measure.map_map (measurable_verticalScaleBlock c m) (measurable_affineBridgeBlock d a b k m L)]
  congr 1
  funext Z
  exact affineBridgeBlock_verticalScale hc d a b k m L Z

theorem blockBridgeMeasure_acceptance_verticalScale {c : ℝ} (hc : 0 < c)
    (d a b : ℝ) (k m : ℕ) (L : Ensemble) :
    blockBridgeMeasure (c ^ 2 * d) a b k m (verticalScale c L)
        {Z | AcceptsBlock a b k m (verticalScale c L) Z} =
      blockBridgeMeasure d a b k m L {Z | AcceptsBlock a b k m L Z} := by
  rw [blockBridgeMeasure_verticalScale hc, Measure.map_apply (measurable_verticalScaleBlock c m)
    (isOpen_acceptsBlock a b k m (verticalScale c L)).measurableSet]
  congr 1
  ext Z
  exact acceptsBlock_verticalScale_iff hc a b k m L Z

theorem avoidanceBlockMeasure_verticalScale {c : ℝ} (hc : 0 < c)
    (d a b : ℝ) (k m : ℕ) (L : Ensemble) (F : Set (Block m)) (hF : MeasurableSet F) :
    avoidanceBlockMeasure (c ^ 2 * d) a b k m (verticalScale c L) F =
      avoidanceBlockMeasure d a b k m L (verticalScaleBlock c ⁻¹' F) := by
  unfold avoidanceBlockMeasure
  dsimp only
  rw [Measure.smul_apply, Measure.smul_apply, blockBridgeMeasure_acceptance_verticalScale hc,
    Measure.restrict_apply hF, Measure.restrict_apply ((measurable_verticalScaleBlock c m) hF),
    blockBridgeMeasure_verticalScale hc, Measure.map_apply (measurable_verticalScaleBlock c m)
      (hF.inter (isOpen_acceptsBlock a b k m (verticalScale c L)).measurableSet),
    preimage_inter]
  congr 2
  ext Z
  exact and_congr_right (fun _ => acceptsBlock_verticalScale_iff hc a b k m L Z)

set_option maxHeartbeats 400000 in
/-- The Brownian Gibbs property transforms under positive height scaling,
with the diffusion multiplied by the squared height factor. -/
theorem HasBrownianGibbs.smul_heights {d c : ℝ} {μ : Measure Ensemble}
    (h : HasBrownianGibbs d μ) (hc : 0 < c) :
    HasBrownianGibbs (c ^ 2 * d) (μ.map (verticalScale c)) := by
  let e := verticalScaleEquiv c hc.ne'
  obtain ⟨hd, hOrder, hBlock⟩ := h
  refine ⟨by positivity, ?_, ?_⟩
  · change ∀ᵐ L ∂(μ.map e), StrictlyOrdered L
    rw [← e.map_ae]
    change ∀ᵐ L ∂μ, StrictlyOrdered (verticalScale c L)
    simpa only [StrictlyOrdered, verticalScale, ContinuousMap.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hc] using hOrder
  · intro a b k m hab
    obtain ⟨hPos, hGiven⟩ := hBlock a b k m hab
    constructor
    · let accepts (L : Ensemble) : Prop :=
        0 < blockBridgeMeasure (c ^ 2 * d) a b k m L {Z | AcceptsBlock a b k m L Z}
      change ∀ᵐ L ∂(μ.map e), accepts L
      apply e.measurableEmbedding.ae_map_iff.mpr
      filter_upwards [hPos] with L hL
      show accepts (verticalScale c L)
      unfold accepts
      rw [blockBridgeMeasure_acceptance_verticalScale hc d a b k m L]
      exact hL
    · intro F hF
      let F' := verticalScaleBlock c ⁻¹' F
      have hF' : MeasurableSet F' := measurable_verticalScaleBlock c m hF
      obtain ⟨hKer, hInt⟩ := hGiven F' hF'
      constructor
      · have hComp := hKer.comp (measurable_verticalScale_exterior c⁻¹ a b k m)
        have hEq (L : Ensemble) :
            avoidanceBlockMeasure (c ^ 2 * d) a b k m L F =
              avoidanceBlockMeasure d a b k m (verticalScale c⁻¹ L) F' := by
          have hh := avoidanceBlockMeasure_verticalScale hc d a b k m (verticalScale c⁻¹ L) F hF
          simpa only [verticalScale_mul, mul_inv_cancel₀ hc.ne', verticalScale_one] using hh
        have hFun :
            (fun L => avoidanceBlockMeasure (c ^ 2 * d) a b k m L F) =
              (fun L => avoidanceBlockMeasure d a b k m L F') ∘ verticalScale c⁻¹ := funext hEq
        rwa [hFun]
      · intro E hE
        let E' := e ⁻¹' E
        have hE' : MeasurableSet[exteriorSigma k m a b] E' := measurable_verticalScale_exterior c a b k m hE
        have hMap : (μ.map e) (E ∩ extractBlock a b k m ⁻¹' F) =
            μ (E' ∩ extractBlock a b k m ⁻¹' F') := by
          rw [e.measurableEmbedding.map_apply]
          congr 1
        change (μ.map e) (E ∩ extractBlock a b k m ⁻¹' F) =
          ∫⁻ L in E, avoidanceBlockMeasure (c ^ 2 * d) a b k m L F ∂(μ.map e)
        rw [hMap, hInt E' hE', e.restrict_map, lintegral_map_equiv]
        apply lintegral_congr
        intro L
        exact (avoidanceBlockMeasure_verticalScale hc d a b k m L F hF).symm

/-- The normalization required to apply Aggarwal–Huang to a diffusion-two
ensemble. -/
theorem HasBrownianGibbs.standardize_diffusion_two {μ : Measure Ensemble}
    (h : HasBrownianGibbs 2 μ) :
    HasBrownianGibbs 1 (μ.map (verticalScale (Real.sqrt 2)⁻¹)) := by
  have hS : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hEq : (Real.sqrt 2)⁻¹ ^ 2 * 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simpa only [hEq] using h.smul_heights (inv_pos.mpr hS)

end

end SixVertexJams.LineEnsemble
