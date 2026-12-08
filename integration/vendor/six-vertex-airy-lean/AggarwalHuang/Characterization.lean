import Mathlib.MeasureTheory.Order.Group.Lattice
import AggarwalHuang.AffineTails
import SixVertexJams.AiryTracyWidom
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Characterization and removal of the random slope

Definitions 2.4 and 2.7, Assumption 2.8, Theorem 2.9, and Section 3.7
of Aggarwal–Huang, arXiv:2308.11908v2, in the normalization with
diffusion one and parabola `-t² / √2`. The affine characterization
is stated as a proposition. The reduction to the deterministic slope
of Corollary 2.11(2) is a theorem.
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def parabola : Probe.ContinuousPath :=
  ⟨fun t => t^2, continuous_id.pow 2⟩

/-- The law of `S_j(t) + a*t + b`, with `S` obtained from a stationary
Airy sample by the parabolic shift and diffusion-one rescaling. -/
def affineParabolicAiry (z : Ensemble × (ℝ × ℝ)) : Ensemble := fun i =>
  (Real.sqrt 2)⁻¹ • (z.1 i - parabola) +
    z.2.1 • ContinuousMap.id ℝ + ContinuousMap.const ℝ z.2.2

theorem measurable_affineParabolicAiry : Measurable affineParabolicAiry := by
  apply measurable_pi_lambda
  intro i
  have hHeight : Continuous (fun f : Probe.ContinuousPath => (Real.sqrt 2)⁻¹ • (f - parabola)) :=
    by fun_prop
  have hSlope : Continuous (fun a : ℝ => a • (ContinuousMap.id ℝ : Probe.ContinuousPath)) :=
    continuous_id.smul continuous_const
  exact ((hHeight.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).add
    (hSlope.measurable.comp (measurable_fst.comp measurable_snd))).add
      (ContinuousMap.continuous_const'.measurable.comp (measurable_snd.comp measurable_snd))

def parabolicAiryWithSlope (slope : ℝ) (z : Ensemble × ℝ) : Ensemble :=
  affineParabolicAiry (z.1, (slope, z.2))

theorem measurable_parabolicAiryWithSlope (slope : ℝ) :
    Measurable (parabolicAiryWithSlope slope) :=
  measurable_affineParabolicAiry.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- The centered top curve in the parabola coordinates of the paper. -/
def parabolicResidual (slope t : ℝ) (L : Ensemble) : ℝ :=
  L 0 t + t^2 / Real.sqrt 2 - slope*t

theorem measurable_parabolicResidual (slope t : ℝ) :
    Measurable (parabolicResidual slope t) :=
  ((measurable_eval 0 t).add measurable_const).sub measurable_const

/-- The quadratic probability bound in Assumption 2.8. -/
def HasParabolicDecay (μ : Measure Ensemble) : Prop :=
  ∀ ε > 0, ∃ C > 1, ∀ t : ℝ,
    μ {L | ε*t^2 + C < |parabolicResidual 0 t L|} ≤ ENNReal.ofReal ε

/-- The independent affine mixture in Theorem 2.9. The two shift
coefficients have a joint law, which may have dependencies. -/
def HasIndependentAffineAiryShift (μ : Measure Ensemble) : Prop :=
  ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
    ∃ shifts : ProbabilityMeasure (ℝ × ℝ),
      μ = ((A : Measure Ensemble).prod (shifts : Measure (ℝ × ℝ))).map affineParabolicAiry

/-- The statement of Theorem 2.9, in the paper's diffusion-one coordinates. -/
def StrongCharacterization : Prop :=
  ∀ μ : ProbabilityMeasure Ensemble, HasBrownianGibbs 1 (μ : Measure Ensemble) →
    HasParabolicDecay (μ : Measure Ensemble) → HasIndependentAffineAiryShift (μ : Measure Ensemble)

/-- The conclusion of Corollary 2.11(2) for curvature `1 / √2`. -/
def HasIndependentAiryShiftAtSlope (μ : Measure Ensemble) (slope : ℝ) : Prop :=
  ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
    ∃ shift : ProbabilityMeasure ℝ,
      μ = ((A : Measure Ensemble).prod (shift : Measure ℝ)).map (parabolicAiryWithSlope slope)

theorem parabolicDecay_of_sublinearTails {μ : Measure Ensemble} {slope : ℝ}
    (h : HasSublinearTails μ (parabolicResidual slope)) : HasParabolicDecay μ := by
  intro ε hε
  obtain ⟨C, hC, hTail⟩ := h ε hε
  let a := ε + |slope|
  let b := a/(2*ε)
  refine ⟨C + ε*b^2, lt_of_lt_of_le hC (le_add_of_nonneg_right (by positivity)), fun t => ?_⟩
  apply (measure_mono (t := {L | ε*|t|+C < |parabolicResidual slope t L|}) ?_).trans (hTail t)
  intro L hL
  change ε*t^2 + (C+ε*b^2) < |parabolicResidual 0 t L| at hL
  by_contra hn
  change ¬ (ε*|t|+C < |parabolicResidual slope t L|) at hn
  have hSmall := le_of_not_gt hn
  have hTri : |parabolicResidual 0 t L| ≤ |parabolicResidual slope t L| + |slope| * |t| := by
    simpa only [parabolicResidual, zero_mul, sub_zero, sub_add_cancel, abs_mul] using
      abs_add_le (parabolicResidual slope t L) (slope*t)
  have hA : a = 2*ε*b := by
    dsimp only [b]
    field_simp [hε.ne']
  have hY : a * |t| ≤ ε*t^2 + ε*b^2 := by
    rw [hA, ← sq_abs]
    nlinarith only [mul_nonneg hε.le (sq_nonneg (|t|-b))]
  dsimp only [a] at hY
  rw [add_mul] at hY
  linarith only [hL,hSmall,hTri,hY]

/-- Stationarity of the top marginal, derived from the same-time kernel. -/
theorem airyTop_mappedMeasure_eq {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble)) (s t : ℝ) :
    (A : Measure Ensemble).map (fun L => L 0 s) =
      (A : Measure Ensemble).map (fun L => L 0 t) := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_eval 0 s) measurableSet_Iic,
    Measure.map_apply (measurable_eval 0 t) measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (Airy.probability_top_le_eq_tracyWidomGUECDF hA s x).trans
    (Airy.probability_top_le_eq_tracyWidomGUECDF hA t x).symm

private def airyAndIntercept (t : ℝ) (z : Ensemble × (ℝ × ℝ)) : ℝ :=
  (Real.sqrt 2)⁻¹ * z.1 0 t + z.2.2

private theorem measurable_airyAndIntercept (t : ℝ) : Measurable (airyAndIntercept t) :=
  (measurable_const.mul ((measurable_eval 0 t).comp measurable_fst)).add
    (measurable_snd.comp measurable_snd)

private theorem airyAndIntercept_mappedMeasure_eq {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (ν : ProbabilityMeasure (ℝ × ℝ)) (s t : ℝ) :
    ((A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))).map (airyAndIntercept s) =
    ((A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))).map (airyAndIntercept t) := by
  let g (z : ℝ × (ℝ × ℝ)) := (Real.sqrt 2)⁻¹ * z.1 + z.2.2
  have hg : Measurable g := (measurable_const.mul measurable_fst).add
    (measurable_snd.comp measurable_snd)
  have he (x : ℝ) : ((A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))).map
      (airyAndIntercept x) = (((A : Measure Ensemble).map (fun L => L 0 x)).prod (ν : Measure (ℝ × ℝ))).map g := by
    have hProd :
        (((A : Measure Ensemble).map (fun L => L 0 x)).prod (ν : Measure (ℝ × ℝ))) =
          ((A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))).map (Prod.map (fun L => L 0 x) id) := by
      rw [← Measure.map_prod_map _ _ (measurable_eval 0 x) measurable_id, Measure.map_id]
    rw [hProd, Measure.map_map hg ((measurable_eval 0 x).prodMap measurable_id)]
    rfl
  rw [he s, he t, airyTop_mappedMeasure_eq hA s t]

private theorem airyAndIntercept_hasSublinearTails {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble)) (ν : ProbabilityMeasure (ℝ × ℝ)) :
    HasSublinearTails ((A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))) airyAndIntercept := by
  intro ε hε
  let μ := (A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))
  obtain ⟨C,hC,hTail⟩ := exists_abs_tail_le μ (measurable_airyAndIntercept 0)
    (ENNReal.ofReal_pos.mpr hε)
  refine ⟨C,hC,fun t => ?_⟩
  have h := congrArg (fun m : Measure ℝ => m {x | C < |x|})
    (airyAndIntercept_mappedMeasure_eq hA ν t 0)
  have hB : MeasurableSet {x : ℝ | C < |x|} :=
    measurableSet_lt measurable_const measurable_id.abs
  rw [Measure.map_apply (measurable_airyAndIntercept t) hB,
    Measure.map_apply (measurable_airyAndIntercept 0) hB] at h
  exact (measure_mono (t := {z | C < |airyAndIntercept t z|}) (fun z hz =>
    (le_add_of_nonneg_left (mul_nonneg hε.le (abs_nonneg t))).trans_lt hz)).trans
      (h.le.trans hTail)

/-- Section 3.7. In an affine mixture, the sublinear upper and lower
tails of (2.5) force the slope distribution to be concentrated at `slope`. -/
theorem independentAiryShiftAtSlope_of_affine
    {μ : Measure Ensemble} {slope : ℝ} (hAffine : HasIndependentAffineAiryShift μ)
    (hTail : HasSublinearTails μ (parabolicResidual slope)) :
    HasIndependentAiryShiftAtSlope μ slope := by
  rcases hAffine with ⟨A,hA,ν,hLaw⟩
  let Q := (A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))
  let δ (z : Ensemble × (ℝ × ℝ)) := z.2.1 - slope
  have hMap (t : ℝ) (z : Ensemble × (ℝ × ℝ)) :
      parabolicResidual slope t (affineParabolicAiry z) = airyAndIntercept t z + t*δ z := by
    simp only [parabolicResidual, affineParabolicAiry, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sub_apply, parabola,
      ContinuousMap.coe_mk, ContinuousMap.id_apply, ContinuousMap.const_apply,
      airyAndIntercept, δ, div_eq_mul_inv]
    ring
  have hY : HasSublinearTails Q (fun t z => airyAndIntercept t z + t*δ z) := by
    intro ε hε
    obtain ⟨C,hC,hB⟩ := hTail ε hε
    refine ⟨C,hC,fun t => ?_⟩
    have hSet : MeasurableSet {L | ε*|t|+C < |parabolicResidual slope t L|} :=
      measurableSet_lt measurable_const (measurable_parabolicResidual slope t).abs
    have h := hB t
    rw [hLaw, Measure.map_apply measurable_affineParabolicAiry hSet] at h
    simpa only [preimage_setOf_eq, hMap] using h
  have hSlope := ae_slope_eq_zero_of_sublinearTails (airyAndIntercept_hasSublinearTails hA ν) hY
  let shift := ν.map Prod.snd
  refine ⟨A,hA,shift,hLaw.trans ?_⟩
  let p : (Ensemble × (ℝ × ℝ)) → Ensemble × ℝ := Prod.map id Prod.snd
  have hp : Measurable p := measurable_id.prodMap measurable_snd
  have hP : Q.map p = (A : Measure Ensemble).prod (shift : Measure ℝ) := by
    change ((A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))).map p =
      (A : Measure Ensemble).prod ((ν : Measure (ℝ × ℝ)).map Prod.snd)
    rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id]
  rw [← hP, Measure.map_map (measurable_parabolicAiryWithSlope slope) hp]
  apply Measure.map_congr
  filter_upwards [hSlope] with z hz
  rcases z with ⟨L,a,b⟩
  change a - slope = 0 at hz
  change affineParabolicAiry (L,(a,b)) = affineParabolicAiry (L,(slope,b))
  rw [sub_eq_zero.mp hz]

/-- The deduction of Corollary 2.11(2) from Theorem 2.9 at the reference
curvature. -/
theorem characterization_atSlope_of_strongCharacterization
    (hStrong : StrongCharacterization) (μ : ProbabilityMeasure Ensemble) (slope : ℝ)
    (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTail : HasSublinearTails (μ : Measure Ensemble) (parabolicResidual slope)) :
    HasIndependentAiryShiftAtSlope (μ : Measure Ensemble) slope :=
  independentAiryShiftAtSlope_of_affine
    (hStrong μ hGibbs (parabolicDecay_of_sublinearTails hTail)) hTail

/-- The normalized zero-slope corollary used in the six-vertex project. -/
theorem zeroSlopeCharacterization_of_strongCharacterization
    (hStrong : StrongCharacterization) (μ : ProbabilityMeasure Ensemble)
    (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTight : HasTightParabola (μ : Measure Ensemble)) :
    HasIndependentAiryShiftAtSlope (μ : Measure Ensemble) 0 := by
  apply characterization_atSlope_of_strongCharacterization hStrong μ 0 hGibbs
  intro ε hε
  obtain ⟨M,hM⟩ := hTight ε hε
  refine ⟨max 2 M, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun t => ?_⟩
  have h := ENNReal.ofReal_le_ofReal (hM t)
  change ENNReal.ofReal (((μ : Measure Ensemble) {L | M < |L 0 t + t^2/Real.sqrt 2|}).toReal) ≤ _ at h
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  refine (measure_mono (t := {L : Ensemble | M < |L 0 t + t^2/Real.sqrt 2|}) ?_).trans h
  intro L hL
  simp only [mem_setOf_eq, parabolicResidual, zero_mul, sub_zero] at hL ⊢
  exact ((le_max_right _ _).trans (le_add_of_nonneg_left (mul_nonneg hε.le (abs_nonneg t)))).trans_lt hL

/-- The specialization with the same product-law conclusion as the
statement used by the six-vertex formalization. -/
theorem sixVertexCharacterization_of_strongCharacterization
    (hStrong : StrongCharacterization) (μ : ProbabilityMeasure Ensemble)
    (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTight : HasTightParabola (μ : Measure Ensemble)) :
    ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
      ∃ C : ProbabilityMeasure ℝ, (μ : Measure Ensemble) =
        ((A : Measure Ensemble).prod (C : Measure ℝ)).map
          (fun z i => (Real.sqrt 2)⁻¹ • (z.1 i - parabola) + ContinuousMap.const ℝ z.2) := by
  obtain ⟨A,hA,C,hLaw⟩ := zeroSlopeCharacterization_of_strongCharacterization hStrong μ hGibbs hTight
  have hEq : parabolicAiryWithSlope 0 =
      (fun (z : Ensemble × ℝ) i => (Real.sqrt 2)⁻¹ • (z.1 i - parabola) + ContinuousMap.const ℝ z.2) := by
    funext z i
    change (Real.sqrt 2)⁻¹ • (z.1 i - parabola) + (0 : ℝ) • ContinuousMap.id ℝ +
      ContinuousMap.const ℝ z.2 = _
    rw [zero_smul, add_zero]
  exact ⟨A,hA,C,hLaw.trans (congrArg (fun f => Measure.map f ((A : Measure Ensemble).prod (C : Measure ℝ))) hEq)⟩

end

end AggarwalHuang
