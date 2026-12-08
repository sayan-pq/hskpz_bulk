import SixVertexJams.BrownianGibbs
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Affine shift invariance of Brownian Gibbs resampling

Remark 4.3 of Aggarwal–Huang. Adding a deterministic affine path to every
curve shifts the bridge endpoints and preserves all non-intersection tests.
-/

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory Brownian
open scoped ENNReal Topology

noncomputable section

/-- Add the same deterministic affine function to every curve. -/
def affineShift (slope intercept : ℝ) (L : Ensemble) : Ensemble :=
  fun i => L i + ⟨fun t => slope * t + intercept, by fun_prop⟩

@[simp]
theorem affineShift_apply (slope intercept : ℝ) (L : Ensemble) (i : ℕ) (t : ℝ) :
    affineShift slope intercept L i t = L i t + (slope * t + intercept) := rfl

/-- The same shift on a block, parametrized on the unit interval. -/
def affineShiftBlock (slope intercept a b : ℝ) {m : ℕ} (Z : Block m) : Block m :=
  fun i => Z i + ⟨fun t => slope * physicalTime a b t + intercept, by fun_prop⟩

@[simp]
theorem affineShiftBlock_apply (slope intercept a b : ℝ) {m : ℕ} (Z : Block m)
    (i : Fin (m+1)) (t : UnitTime) :
    affineShiftBlock slope intercept a b Z i t =
      Z i t + (slope * physicalTime a b t + intercept) := rfl

theorem continuous_affineShift (slope intercept : ℝ) : Continuous (affineShift slope intercept) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).add continuous_const

theorem measurable_affineShift (slope intercept : ℝ) : Measurable (affineShift slope intercept) :=
  (continuous_affineShift slope intercept).measurable

theorem measurable_affineShiftBlock (slope intercept a b : ℝ) (m : ℕ) :
    Measurable (@affineShiftBlock slope intercept a b m) := by
  refine (continuous_pi fun i => ?_).measurable
  exact (continuous_apply i).add continuous_const

theorem measurable_affineShift_exterior (slope intercept a b : ℝ) (k m : ℕ) :
    Measurable[exteriorSigma k m a b, exteriorSigma k m a b] (affineShift slope intercept) := by
  rw [measurable_iff_comap_le]
  unfold exteriorSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun i => iSup_le fun t => iSup_le fun ht => ?_
  apply le_trans _ (le_iSup_of_le i (le_iSup_of_le t (le_iSup _ ht)))
  have h : Measurable (fun y : ℝ => y + (slope * t + intercept)) := by fun_prop
  change (inferInstance : MeasurableSpace ℝ).comap
    ((fun y : ℝ => y + (slope * t + intercept)) ∘ (fun L : Ensemble => L i t)) ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h.comap_le

theorem affineShift_comp (p q u v : ℝ) (L : Ensemble) :
    affineShift p q (affineShift u v L) = affineShift (p+u) (q+v) L := by
  funext i
  ext t
  simp only [affineShift_apply]
  ring

@[simp] theorem affineShift_zero (L : Ensemble) : affineShift 0 0 L = L := by
  funext i
  ext t
  simp

/-- The invertible change of variables adding a deterministic affine function. -/
def affineShiftEquiv (slope intercept : ℝ) : Ensemble ≃ᵐ Ensemble where
  toFun := affineShift slope intercept
  invFun := affineShift (-slope) (-intercept)
  left_inv L := by simp [affineShift_comp]
  right_inv L := by simp [affineShift_comp]
  measurable_toFun := measurable_affineShift slope intercept
  measurable_invFun := measurable_affineShift (-slope) (-intercept)

theorem extractBlock_affineShift (slope intercept a b : ℝ) (k m : ℕ) (L : Ensemble) :
    extractBlock a b k m (affineShift slope intercept L) =
      affineShiftBlock slope intercept a b (extractBlock a b k m L) := by
  funext i
  ext t
  rfl

theorem acceptsBlock_affineShift_iff (slope intercept a b : ℝ) (k m : ℕ) (L : Ensemble)
    (Z : Block m) :
    AcceptsBlock a b k m (affineShift slope intercept L) (affineShiftBlock slope intercept a b Z) ↔
      AcceptsBlock a b k m L Z := by
  simp only [AcceptsBlock, affineShift_apply, affineShiftBlock_apply, add_lt_add_iff_right]

private theorem affineBridgeBlock_affineShift (slope intercept d a b : ℝ) (k m : ℕ)
    (L : Ensemble) (Z : Block m) :
    affineBridgeBlock d a b k m (affineShift slope intercept L) Z =
      affineShiftBlock slope intercept a b (affineBridgeBlock d a b k m L Z) := by
  funext i
  ext t
  simp only [affineShiftBlock_apply, affineBridgeBlock, ContinuousMap.add_apply,
    unitChord_apply, affineShift_apply, physicalTime_apply]
  ring

theorem blockBridgeMeasure_affineShift (slope intercept d a b : ℝ) (k m : ℕ)
    (L : Ensemble) :
    blockBridgeMeasure d a b k m (affineShift slope intercept L) =
      (blockBridgeMeasure d a b k m L).map (affineShiftBlock slope intercept a b) := by
  unfold blockBridgeMeasure
  rw [Measure.map_map (measurable_affineShiftBlock slope intercept a b m)
    (measurable_affineBridgeBlock d a b k m L)]
  congr 1
  funext Z
  exact affineBridgeBlock_affineShift slope intercept d a b k m L Z

theorem blockBridgeMeasure_acceptance_affineShift (slope intercept d a b : ℝ) (k m : ℕ)
    (L : Ensemble) :
    blockBridgeMeasure d a b k m (affineShift slope intercept L)
        {Z | AcceptsBlock a b k m (affineShift slope intercept L) Z} =
      blockBridgeMeasure d a b k m L {Z | AcceptsBlock a b k m L Z} := by
  rw [blockBridgeMeasure_affineShift,
    Measure.map_apply (measurable_affineShiftBlock slope intercept a b m)
      (isOpen_acceptsBlock a b k m (affineShift slope intercept L)).measurableSet]
  congr 1
  ext Z
  exact acceptsBlock_affineShift_iff slope intercept a b k m L Z

theorem avoidanceBlockMeasure_affineShift (slope intercept d a b : ℝ) (k m : ℕ)
    (L : Ensemble) (F : Set (Block m)) (hF : MeasurableSet F) :
    avoidanceBlockMeasure d a b k m (affineShift slope intercept L) F =
      avoidanceBlockMeasure d a b k m L (affineShiftBlock slope intercept a b ⁻¹' F) := by
  unfold avoidanceBlockMeasure
  dsimp only
  rw [Measure.smul_apply, Measure.smul_apply, blockBridgeMeasure_acceptance_affineShift,
    Measure.restrict_apply hF,
    Measure.restrict_apply ((measurable_affineShiftBlock slope intercept a b m) hF),
    blockBridgeMeasure_affineShift, Measure.map_apply (measurable_affineShiftBlock slope intercept a b m)
      (hF.inter (isOpen_acceptsBlock a b k m (affineShift slope intercept L)).measurableSet),
    preimage_inter]
  congr 2
  ext Z
  exact and_congr_right (fun _ => acceptsBlock_affineShift_iff slope intercept a b k m L Z)

set_option maxHeartbeats 750000 in
/-- Adding a deterministic common affine path preserves the Brownian Gibbs property. -/
theorem HasBrownianGibbs.add_affine {d : ℝ} {μ : Measure Ensemble}
    (h : HasBrownianGibbs d μ) (slope intercept : ℝ) :
    HasBrownianGibbs d (μ.map (affineShift slope intercept)) := by
  let e := affineShiftEquiv slope intercept
  obtain ⟨hd, hOrder, hBlock⟩ := h
  refine ⟨hd, ?_, ?_⟩
  · change ∀ᵐ L ∂(μ.map e), StrictlyOrdered L
    rw [← e.map_ae]
    change ∀ᵐ L ∂μ, StrictlyOrdered (affineShift slope intercept L)
    simpa only [StrictlyOrdered, affineShift_apply, add_lt_add_iff_right] using hOrder
  · intro a b k m hab
    obtain ⟨hPos, hGiven⟩ := hBlock a b k m hab
    constructor
    · change ∀ᵐ L ∂(μ.map e), 0 < blockBridgeMeasure d a b k m L
        {Z | AcceptsBlock a b k m L Z}
      rw [← e.map_ae]
      change ∀ᵐ L ∂μ, 0 < blockBridgeMeasure d a b k m (affineShift slope intercept L)
          {Z | AcceptsBlock a b k m (affineShift slope intercept L) Z}
      simpa only [blockBridgeMeasure_acceptance_affineShift] using hPos
    · intro F hF
      let F' := affineShiftBlock slope intercept a b ⁻¹' F
      have hF' : MeasurableSet F' := measurable_affineShiftBlock slope intercept a b m hF
      obtain ⟨hKer, hInt⟩ := hGiven F' hF'
      constructor
      · have hComp := hKer.comp (measurable_affineShift_exterior (-slope) (-intercept) a b k m)
        have hEq (L : Ensemble) :
            avoidanceBlockMeasure d a b k m L F =
              avoidanceBlockMeasure d a b k m (affineShift (-slope) (-intercept) L) F' := by
          have hh := avoidanceBlockMeasure_affineShift slope intercept d a b k m
            (affineShift (-slope) (-intercept) L) F hF
          simpa only [affineShift_comp, add_neg_cancel, affineShift_zero] using hh
        have hFun :
            (fun L => avoidanceBlockMeasure d a b k m L F) =
              (fun L => avoidanceBlockMeasure d a b k m L F') ∘
                affineShift (-slope) (-intercept) := funext hEq
        rwa [hFun]
      · intro E hE
        let E' := e ⁻¹' E
        have hE' : MeasurableSet[exteriorSigma k m a b] E' :=
          measurable_affineShift_exterior slope intercept a b k m hE
        have hMap : (μ.map e) (E ∩ extractBlock a b k m ⁻¹' F) =
            μ (E' ∩ extractBlock a b k m ⁻¹' F') := by
          rw [e.measurableEmbedding.map_apply]
          congr 1
        change (μ.map e) (E ∩ extractBlock a b k m ⁻¹' F) =
          ∫⁻ L in E, avoidanceBlockMeasure d a b k m L F ∂(μ.map e)
        rw [hMap, hInt E' hE', e.restrict_map, lintegral_map_equiv]
        apply lintegral_congr
        intro L
        exact (avoidanceBlockMeasure_affineShift slope intercept d a b k m L F hF).symm

end

end SixVertexJams.LineEnsemble
