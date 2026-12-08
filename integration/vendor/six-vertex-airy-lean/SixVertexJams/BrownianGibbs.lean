import AHPortCompat
import SixVertexJams.BrownianCompactInterval
import SixVertexJams.ContinuumProbe

/-!
# Continuous line ensembles and Brownian Gibbs resampling

Line indices start at zero in Lean. A block of `m + 1` consecutive curves
is represented on `[0,1]` using the affine time change from `[a,b]`.
The bridge law is constructed from the proved Brownian bridge measure.
-/

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory Filter Brownian
open scoped Topology ENNReal

noncomputable section

abbrev Ensemble := ℕ → Probe.ContinuousPath
abbrev Block (m : ℕ) := Fin (m + 1) → UnitPath

def StrictlyOrdered (L : Ensemble) : Prop := ∀ (i : ℕ) (t : ℝ), L (i + 1) t < L i t

theorem measurable_eval (i : ℕ) (t : ℝ) : Measurable (fun L : Ensemble => L i t) :=
  (continuous_eval_const t : Continuous (fun f : Probe.ContinuousPath => f t)).measurable.comp
    (measurable_pi_apply i)

/-- The sigma algebra from evaluations outside the open resampling block. -/
def exteriorSigma (k m : ℕ) (a b : ℝ) : MeasurableSpace Ensemble :=
  ⨆ (i : ℕ) (t : ℝ) (_ : ¬ (i ∈ Icc k (k + m) ∧ t ∈ Ioo a b)),
    MeasurableSpace.comap (fun L : Ensemble => L i t) (inferInstance : MeasurableSpace ℝ)

theorem exteriorSigma_le (k m : ℕ) (a b : ℝ) :
    exteriorSigma k m a b ≤ (inferInstance : MeasurableSpace Ensemble) := by
  unfold exteriorSigma
  exact iSup_le fun i => iSup_le fun t => iSup_le fun _ => (measurable_eval i t).comap_le

def physicalTime (a b : ℝ) : C(UnitTime, ℝ) :=
  ⟨fun t => a + (b - a) * (t : ℝ), continuous_const.add (continuous_const.mul continuous_subtype_val)⟩

@[simp] theorem physicalTime_apply (a b : ℝ) (t : UnitTime) : physicalTime a b t = a + (b - a) * (t : ℝ) := rfl

def extractBlock (a b : ℝ) (k m : ℕ) (L : Ensemble) : Block m :=
  fun i => (L (k + i)).comp (physicalTime a b)

theorem measurable_extractBlock (a b : ℝ) (k m : ℕ) : Measurable (extractBlock a b k m) := by
  apply measurable_pi_lambda
  intro i
  exact (ContinuousMap.continuous_precomp (physicalTime a b)).measurable.comp (measurable_pi_apply (k + i.val))

/-- The unconditioned bridge samples with endpoint and variance rescaling. -/
def affineBridgeBlock (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) (Z : Block m) : Block m :=
  fun i => unitChord (L (k + i) a) (L (k + i) b) + Real.sqrt (diffusion * (b - a)) • Z i

theorem continuous_affineBridgeBlock (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) :
    Continuous (affineBridgeBlock diffusion a b k m L) := by
  apply continuous_pi
  intro i
  change Continuous ((fun _ : Block m => unitChord (L (k+i) a) (L (k+i) b)) +
    ((fun _ : Block m => Real.sqrt (diffusion*(b-a))) • fun Z : Block m => Z i))
  exact continuous_const.add (continuous_const.smul (continuous_apply i))

theorem measurable_affineBridgeBlock (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) :
    Measurable (affineBridgeBlock diffusion a b k m L) := by
  apply Measurable.of_eval
  intro i
  have hc : Continuous ((fun _ : UnitPath => unitChord (L (k+i) a) (L (k+i) b)) +
      ((fun _ : UnitPath => Real.sqrt (diffusion*(b-a))) • id)) :=
    continuous_const.add (continuous_const.smul continuous_id)
  exact hc.measurable.comp (measurable_pi_apply i)

def blockBridgeMeasure (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) : Measure (Block m) :=
  (Measure.pi fun _ : Fin (m + 1) => brownianUnitBridgeMeasure).map (affineBridgeBlock diffusion a b k m L)

instance blockBridgeMeasure_isProbability (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) :
    IsProbabilityMeasure (blockBridgeMeasure diffusion a b k m L) :=
  Measure.isProbabilityMeasure_map (measurable_affineBridgeBlock diffusion a b k m L).aemeasurable

/-- Admissible blocks stay strictly ordered and avoid both exterior neighbors.
The top block has only a lower neighbor. -/
def AcceptsBlock (a b : ℝ) (k m : ℕ) (L : Ensemble) (Z : Block m) : Prop :=
  (∀ (i : Fin m) (t : UnitTime), Z i.succ t < Z i.castSucc t) ∧
  (∀ t : UnitTime, L (k + m + 1) (physicalTime a b t) < Z (Fin.last m) t) ∧
  (0 < k → ∀ t : UnitTime, Z 0 t < L (k - 1) (physicalTime a b t))

private theorem isOpen_posUnitPath : IsOpen {f : UnitPath | ∀ t, 0 < f t} := by
  have h : IsOpen {f : UnitPath | MapsTo f univ (Ioi (0 : ℝ))} :=
    ContinuousMap.isOpen_setOf_mapsTo isCompact_univ isOpen_Ioi
  simpa [MapsTo] using h

theorem isOpen_acceptsBlock (a b : ℝ) (k m : ℕ) (L : Ensemble) :
    IsOpen {Z : Block m | AcceptsBlock a b k m L Z} := by
  let A (i : Fin m) : Set (Block m) := {Z | ∀ t : UnitTime, Z i.succ t < Z i.castSucc t}
  let B : Set (Block m) := {Z | ∀ t : UnitTime, L (k + m + 1) (physicalTime a b t) < Z (Fin.last m) t}
  let C : Set (Block m) := {Z | 0 < k → ∀ t : UnitTime, Z 0 t < L (k - 1) (physicalTime a b t)}
  have hv (i : Fin (m + 1)) : Continuous (fun Z : Block m => Z i) := continuous_apply i
  have hA (i : Fin m) : IsOpen (A i) := by
    have h := isOpen_posUnitPath.preimage ((hv i.castSucc).sub (hv i.succ))
    simpa only [A, Set.preimage, Set.mem_ofPred_eq, Pi.sub_apply, sub_apply, sub_pos] using h
  have hB : IsOpen B := by
    have h := isOpen_posUnitPath.preimage ((hv (Fin.last m)).sub
      (continuous_const (y := (L (k + m + 1)).comp (physicalTime a b))))
    simpa only [B, Set.preimage, Set.mem_ofPred_eq, Pi.sub_apply, sub_apply, ContinuousMap.comp_apply, sub_pos] using h
  have hC : IsOpen C := by
    by_cases hk : 0 < k
    · have h := isOpen_posUnitPath.preimage ((continuous_const
          (y := (L (k - 1)).comp (physicalTime a b))).sub (hv 0))
      simpa only [C, hk, true_implies, Set.preimage, Set.mem_ofPred_eq, Pi.sub_apply, sub_apply,
        ContinuousMap.comp_apply, sub_pos] using h
    · have h : C = univ := by ext Z; simp [C, hk]
      rw [h]
      exact isOpen_univ
  have hE : {Z : Block m | AcceptsBlock a b k m L Z} = (⋂ i, A i) ∩ B ∩ C := by
    ext Z
    exact ⟨fun h => ⟨⟨mem_iInter.mpr h.1, h.2.1⟩, h.2.2⟩,
      fun h => ⟨mem_iInter.mp h.1.1, h.1.2, h.2⟩⟩
  rw [hE]
  exact ((isOpen_iInter_of_finite hA).inter hB).inter hC

def avoidanceBlockMeasure (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) : Measure (Block m) :=
  let μ := blockBridgeMeasure diffusion a b k m L
  let A := {Z | AcceptsBlock a b k m L Z}
  (μ A)⁻¹ • μ.restrict A

theorem avoidanceBlockMeasure_isProbability (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble)
    (h : 0 < blockBridgeMeasure diffusion a b k m L {Z | AcceptsBlock a b k m L Z}) :
    IsProbabilityMeasure (avoidanceBlockMeasure diffusion a b k m L) := by
  constructor
  rw [avoidanceBlockMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)

/-- The Brownian Gibbs property in its integrated conditional-law form.
The exterior contains both endpoints and all curves outside the block. -/
def HasBrownianGibbs (diffusion : ℝ) (μ : Measure Ensemble) : Prop :=
  0 < diffusion ∧ (∀ᵐ L ∂μ, StrictlyOrdered L) ∧
    ∀ (a b : ℝ) (k m : ℕ), a < b →
      (∀ᵐ L ∂μ, 0 < blockBridgeMeasure diffusion a b k m L {Z | AcceptsBlock a b k m L Z}) ∧
      ∀ F : Set (Block m), MeasurableSet F →
        Measurable[exteriorSigma k m a b, inferInstance] (fun L => avoidanceBlockMeasure diffusion a b k m L F) ∧
        ∀ E : Set Ensemble, MeasurableSet[exteriorSigma k m a b] E →
          μ (E ∩ extractBlock a b k m ⁻¹' F) = ∫⁻ L in E, avoidanceBlockMeasure diffusion a b k m L F ∂μ

/-- The uniform parabola-centered condition in Theorem 6.6 of the manuscript. -/
def HasTightParabola (μ : Measure Ensemble) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ t : ℝ,
    μ.real {L | M < |L 0 t + t ^ 2 / Real.sqrt 2|} ≤ ε

end

end SixVertexJams.LineEnsemble
