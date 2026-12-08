import SixVertexJams.BrownianGibbsScaling

/-!
# Time scaling of Brownian Gibbs resampling

The transformation in Aggarwal–Huang, Remark 2.10, is the composition
of a time dilation and the corresponding inverse spatial dilation.
-/

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory Brownian
open scoped ENNReal Topology

noncomputable section

/-- Observe an ensemble at time `c * t` in place of time `t`. -/
def timeScale (c : ℝ) (L : Ensemble) : Ensemble :=
  fun i => (L i).comp ⟨fun t => c * t, by fun_prop⟩

@[simp]
theorem timeScale_apply (c : ℝ) (L : Ensemble) (i : ℕ) (t : ℝ) :
    timeScale c L i t = L i (c*t) := rfl

theorem continuous_timeScale (c : ℝ) : Continuous (timeScale c) := by
  apply continuous_pi
  intro i
  exact (ContinuousMap.continuous_precomp
    ⟨fun t : ℝ => c * t, by fun_prop⟩).comp (continuous_apply i)

theorem measurable_timeScale (c : ℝ) : Measurable (timeScale c) :=
  (continuous_timeScale c).measurable

theorem measurable_timeScale_exterior {c : ℝ} (hc : 0 < c) (a b : ℝ) (k m : ℕ) :
    Measurable[exteriorSigma k m (c*a) (c*b), exteriorSigma k m a b] (timeScale c) := by
  rw [measurable_iff_comap_le]
  unfold exteriorSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun i => iSup_le fun t => iSup_le fun ht => ?_
  have ht' : ¬ (i ∈ Icc k (k+m) ∧ c*t ∈ Ioo (c*a) (c*b)) := by
    simpa only [mem_Ioo, mul_lt_mul_iff_right₀ hc] using ht
  change (inferInstance : MeasurableSpace ℝ).comap (fun L : Ensemble => L i (c*t)) ≤ _
  exact le_iSup_of_le i (le_iSup_of_le (c*t) (le_iSup
    (fun _ : ¬ (i ∈ Icc k (k+m) ∧ c*t ∈ Ioo (c*a) (c*b)) =>
      (inferInstance : MeasurableSpace ℝ).comap (fun L : Ensemble => L i (c*t))) ht'))

theorem timeScale_comp (c d : ℝ) (L : Ensemble) :
    timeScale c (timeScale d L) = timeScale (d*c) L := by
  funext i
  ext t
  simp only [timeScale_apply, mul_assoc]

@[simp]
theorem timeScale_one (L : Ensemble) : timeScale 1 L = L := by
  funext i
  ext t
  simp

/-- Nonzero time scaling is an invertible measurable change of path coordinates. -/
def timeScaleEquiv (c : ℝ) (hc : c ≠ 0) : Ensemble ≃ᵐ Ensemble where
  toFun := timeScale c
  invFun := timeScale c⁻¹
  left_inv L := by simp [timeScale_comp, mul_inv_cancel₀ hc]
  right_inv L := by simp [timeScale_comp, inv_mul_cancel₀ hc]
  measurable_toFun := measurable_timeScale c
  measurable_invFun := measurable_timeScale c⁻¹

private theorem physicalTime_timeScale (c a b : ℝ) (t : UnitTime) :
    c * physicalTime a b t = physicalTime (c*a) (c*b) t := by
  simp only [physicalTime_apply]
  ring

theorem extractBlock_timeScale (c a b : ℝ) (k m : ℕ) (L : Ensemble) :
    extractBlock a b k m (timeScale c L) = extractBlock (c*a) (c*b) k m L := by
  funext i
  ext t
  simp only [extractBlock, ContinuousMap.comp_apply, timeScale_apply, physicalTime_timeScale]

theorem acceptsBlock_timeScale_iff (c a b : ℝ) (k m : ℕ) (L : Ensemble) (Z : Block m) :
    AcceptsBlock a b k m (timeScale c L) Z ↔ AcceptsBlock (c*a) (c*b) k m L Z := by
  simp only [AcceptsBlock, timeScale_apply, physicalTime_timeScale]

theorem blockBridgeMeasure_timeScale (c d a b : ℝ) (k m : ℕ) (L : Ensemble) :
    blockBridgeMeasure (c*d) a b k m (timeScale c L) =
      blockBridgeMeasure d (c*a) (c*b) k m L := by
  have hVar : c*d*(b-a) = d*(c*b-c*a) := by ring
  unfold blockBridgeMeasure
  congr 1
  funext Z i
  simp only [affineBridgeBlock, timeScale_apply, hVar]

theorem blockBridgeMeasure_acceptance_timeScale (c d a b : ℝ) (k m : ℕ) (L : Ensemble) :
    blockBridgeMeasure (c*d) a b k m (timeScale c L) {Z | AcceptsBlock a b k m (timeScale c L) Z} =
      blockBridgeMeasure d (c*a) (c*b) k m L {Z | AcceptsBlock (c*a) (c*b) k m L Z} := by
  simp only [blockBridgeMeasure_timeScale, acceptsBlock_timeScale_iff]

theorem avoidanceBlockMeasure_timeScale (c d a b : ℝ) (k m : ℕ) (L : Ensemble) :
    avoidanceBlockMeasure (c*d) a b k m (timeScale c L) =
      avoidanceBlockMeasure d (c*a) (c*b) k m L := by
  simp only [avoidanceBlockMeasure, blockBridgeMeasure_timeScale, acceptsBlock_timeScale_iff]

set_option maxHeartbeats 750000 in
/-- A positive time dilation multiplies the Brownian diffusion by its factor. -/
theorem HasBrownianGibbs.scale_time {c d : ℝ} {μ : Measure Ensemble}
    (h : HasBrownianGibbs d μ) (hc : 0 < c) :
    HasBrownianGibbs (c*d) (μ.map (timeScale c)) := by
  let e := timeScaleEquiv c hc.ne'
  obtain ⟨hd, hOrder, hBlock⟩ := h
  refine ⟨mul_pos hc hd, ?_, ?_⟩
  · change ∀ᵐ L ∂(μ.map e), StrictlyOrdered L
    rw [← e.map_ae]
    change ∀ᵐ L ∂μ, StrictlyOrdered (timeScale c L)
    filter_upwards [hOrder] with L hL
    intro i t
    exact hL i (c*t)
  · intro a b k m hab
    obtain ⟨hPos, hGiven⟩ := hBlock (c*a) (c*b) k m (mul_lt_mul_of_pos_left hab hc)
    constructor
    · change ∀ᵐ L ∂(μ.map e), 0 < blockBridgeMeasure (c*d) a b k m L
        {Z | AcceptsBlock a b k m L Z}
      rw [← e.map_ae]
      change ∀ᵐ L ∂μ, 0 < blockBridgeMeasure (c*d) a b k m (timeScale c L)
        {Z | AcceptsBlock a b k m (timeScale c L) Z}
      simpa only [blockBridgeMeasure_acceptance_timeScale] using hPos
    · intro F hF
      obtain ⟨hKer, hInt⟩ := hGiven F hF
      constructor
      · have hInv :
            Measurable[exteriorSigma k m a b, exteriorSigma k m (c*a) (c*b)] (timeScale c⁻¹) := by
          have h := measurable_timeScale_exterior (inv_pos.mpr hc) (c*a) (c*b) k m
          have ha : c⁻¹ * (c * a) = a := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
          have hb : c⁻¹ * (c * b) = b := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
          change Measurable[exteriorSigma k m (c⁻¹ * (c*a)) (c⁻¹ * (c*b)),
            exteriorSigma k m (c*a) (c*b)] (timeScale c⁻¹) at h
          rwa [ha, hb] at h
        have hFun :
            (fun L => avoidanceBlockMeasure (c*d) a b k m L F) =
              (fun L => avoidanceBlockMeasure d (c*a) (c*b) k m L F) ∘ timeScale c⁻¹ := by
          ext L
          have hCov := avoidanceBlockMeasure_timeScale c d a b k m (timeScale c⁻¹ L)
          simpa only [Function.comp_apply, timeScale_comp, inv_mul_cancel₀ hc.ne', timeScale_one] using
            congrArg (fun ν : Measure (Block m) => ν F) hCov
        rw [hFun]
        exact hKer.comp hInv
      · intro E hE
        let E' := e ⁻¹' E
        have hE' : MeasurableSet[exteriorSigma k m (c*a) (c*b)] E' :=
          measurable_timeScale_exterior hc a b k m hE
        have hMap : (μ.map e) (E ∩ extractBlock a b k m ⁻¹' F) =
            μ (E' ∩ extractBlock (c*a) (c*b) k m ⁻¹' F) := by
          rw [e.measurableEmbedding.map_apply]
          congr 1
          ext L
          simp only [E', preimage_inter, mem_inter_iff, mem_preimage]
          rw [show e L = timeScale c L from rfl, extractBlock_timeScale]
        change (μ.map e) (E ∩ extractBlock a b k m ⁻¹' F) =
          ∫⁻ L in E, avoidanceBlockMeasure (c*d) a b k m L F ∂(μ.map e)
        rw [hMap, hInt E' hE', e.restrict_map, lintegral_map_equiv]
        apply lintegral_congr
        intro L
        exact congrArg (fun ν : Measure (Block m) => ν F)
          (avoidanceBlockMeasure_timeScale c d a b k m L).symm

/-- The rescaling from Remark 2.10 sends `L(t)` to `q⁻¹ L(q²t)`. -/
def parabolicRescale (q : ℝ) (L : Ensemble) : Ensemble :=
  verticalScale q⁻¹ (timeScale (q^2) L)

@[simp] theorem parabolicRescale_apply (q : ℝ) (L : Ensemble) (i : ℕ) (t : ℝ) :
    parabolicRescale q L i t = q⁻¹ * L i (q^2*t) := rfl

theorem measurable_parabolicRescale (q : ℝ) : Measurable (parabolicRescale q) :=
  (measurable_verticalScale q⁻¹).comp (measurable_timeScale (q^2))

theorem HasBrownianGibbs.parabolic_rescale {d q : ℝ} {μ : Measure Ensemble}
    (h : HasBrownianGibbs d μ) (hq : 0 < q) :
    HasBrownianGibbs d (μ.map (parabolicRescale q)) := by
  have hG := (h.scale_time (sq_pos_of_pos hq)).smul_heights (inv_pos.mpr hq)
  have hDiff : q⁻¹ ^ 2 * (q^2*d) = d := by
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hq.ne'), one_mul]
  rwa [hDiff, Measure.map_map (measurable_verticalScale q⁻¹) (measurable_timeScale (q^2))] at hG

end

end SixVertexJams.LineEnsemble
