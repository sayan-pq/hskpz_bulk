import AggarwalHuang.Characterization
import AggarwalHuang.AffineGibbs
import AggarwalHuang.TimeScaleGibbs

/-!
# Curvature normalization in Corollary 2.11

Both parts of the corollary follow from the reference-curvature
characterization by the scaling in equation (2.3).
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The dilation with cubic factor `σ √2` changes the reference
curvature `1 / √2` into `σ`. -/
def curvatureScale (σ : ℝ) : ℝ := (σ * Real.sqrt 2) ^ (1/3 : ℝ)

theorem curvatureScale_pos {σ : ℝ} (hσ : 0 < σ) : 0 < curvatureScale σ :=
  Real.rpow_pos_of_pos (mul_pos hσ (by positivity)) _

theorem curvatureScale_eq_paper {σ : ℝ} (hσ : 0 ≤ σ) :
    curvatureScale σ = (2 : ℝ) ^ (1/6 : ℝ) * σ ^ (1/3 : ℝ) := by
  unfold curvatureScale
  rw [Real.mul_rpow hσ (Real.sqrt_nonneg 2), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  norm_num

theorem curvatureScale_cubed {σ : ℝ} (hσ : 0 < σ) :
    curvatureScale σ ^ 3 = σ * Real.sqrt 2 := by
  have h := Real.rpow_mul_natCast (mul_nonneg hσ.le (Real.sqrt_nonneg 2)) (1/3 : ℝ) 3
  norm_num at h
  exact h.symm

theorem curvatureScale_curvature {σ : ℝ} (hσ : 0 < σ) :
    curvatureScale σ ^ 3 / Real.sqrt 2 = σ := by
  rw [curvatureScale_cubed hσ, mul_div_cancel_right₀ _ (by positivity : 0 < Real.sqrt 2).ne']

/-- The top-curve residual at the given curvature and slope. -/
def curvedResidual (σ slope t : ℝ) (L : Ensemble) : ℝ :=
  L 0 t + σ*t^2 - slope*t

theorem measurable_curvedResidual (σ slope t : ℝ) : Measurable (curvedResidual σ slope t) :=
  ((measurable_eval 0 t).add measurable_const).sub measurable_const

/-- The probability bound (2.4) at curvature `σ`. -/
def HasCurvedParabolicDecay (σ : ℝ) (μ : Measure Ensemble) : Prop :=
  ∀ ε > 0, ∃ C > 1, ∀ t : ℝ,
    μ {L | ε*σ*t^2 + C < |curvedResidual σ 0 t L|} ≤ ENNReal.ofReal ε

/-- The reference Airy path with its Brownian scaling and a common affine shift. -/
def rescaledAffineParabolicAiry (q : ℝ) (z : Ensemble × (ℝ × ℝ)) : Ensemble :=
  affineShift z.2.1 z.2.2 (parabolicRescale q (parabolicAiryWithSlope 0 (z.1, 0)))

theorem measurable_rescaledAffineParabolicAiry (q : ℝ) :
    Measurable (rescaledAffineParabolicAiry q) := by
  let base (z : Ensemble × (ℝ × ℝ)) :=
    parabolicRescale q (parabolicAiryWithSlope 0 (z.1, 0))
  have hBase : Measurable base :=
    (measurable_parabolicRescale q).comp
      ((measurable_parabolicAiryWithSlope 0).comp (measurable_fst.prodMk measurable_const))
  apply measurable_pi_lambda
  intro i
  have hAdd : Continuous (fun z : Probe.ContinuousPath × (ℝ × ℝ) =>
      z.1 + z.2.1 • ContinuousMap.id ℝ + ContinuousMap.const ℝ z.2.2) :=
    (continuous_fst.add ((continuous_fst.comp continuous_snd).smul continuous_const)).add
      (ContinuousMap.continuous_const'.comp (continuous_snd.comp continuous_snd))
  have hEval : Measurable (fun z : Ensemble × (ℝ × ℝ) => base z i) :=
    (measurable_pi_apply i).comp hBase
  have hEq : (fun z : Ensemble × (ℝ × ℝ) => rescaledAffineParabolicAiry q z i) =
      fun z => (fun y : Probe.ContinuousPath × (ℝ × ℝ) =>
        y.1 + y.2.1 • ContinuousMap.id ℝ + ContinuousMap.const ℝ y.2.2) (base z i,z.2) := by
    funext z
    ext t
    simp only [rescaledAffineParabolicAiry, affineShift_apply, base, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.id_apply, ContinuousMap.const_apply]
    ring
  rw [hEq]
  exact hAdd.measurable.comp (hEval.prodMk measurable_snd)

def rescaledParabolicAiryWithSlope (q slope : ℝ) (z : Ensemble × ℝ) : Ensemble :=
  rescaledAffineParabolicAiry q (z.1, (slope, z.2))

theorem measurable_rescaledParabolicAiryWithSlope (q slope : ℝ) :
    Measurable (rescaledParabolicAiryWithSlope q slope) :=
  (measurable_rescaledAffineParabolicAiry q).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- The independent mixture in Corollary 2.11(1). -/
def HasRescaledIndependentAffineAiryShift (q : ℝ) (μ : Measure Ensemble) : Prop :=
  ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
    ∃ shifts : ProbabilityMeasure (ℝ × ℝ),
      μ = ((A : Measure Ensemble).prod (shifts : Measure (ℝ × ℝ))).map
        (rescaledAffineParabolicAiry q)

/-- The independent vertical shift in Corollary 2.11(2). -/
def HasRescaledIndependentAiryShiftAtSlope (q slope : ℝ) (μ : Measure Ensemble) : Prop :=
  ∃ A : ProbabilityMeasure Ensemble, Airy.IsStationaryAiryLaw (A : Measure Ensemble) ∧
    ∃ shift : ProbabilityMeasure ℝ,
      μ = ((A : Measure Ensemble).prod (shift : Measure ℝ)).map
        (rescaledParabolicAiryWithSlope q slope)

private theorem parabolicRescale_inv_apply {q : ℝ} (hq : q ≠ 0) (L : Ensemble) :
    parabolicRescale q (parabolicRescale q⁻¹ L) = L := by
  funext i
  ext t
  have ht : q⁻¹ ^ 2 * (q^2*t) = t := by field_simp
  simp only [parabolicRescale_apply, inv_inv, ht, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

private theorem normalize_residual {q : ℝ} (hq : q ≠ 0) (slope t : ℝ) (L : Ensemble) :
    parabolicResidual (slope/q) t (parabolicRescale q⁻¹ L) =
      q * curvedResidual (q^3/Real.sqrt 2) slope (q⁻¹ ^ 2*t) L := by
  simp only [parabolicResidual, curvedResidual, parabolicRescale_apply, inv_inv]
  field_simp [hq]

set_option maxHeartbeats 1200000 in
private theorem parabolicDecay_normalize {q : ℝ} (hq : 0 < q) {μ : Measure Ensemble}
    (h : HasCurvedParabolicDecay (q^3/Real.sqrt 2) μ) :
    HasParabolicDecay (μ.map (parabolicRescale q⁻¹)) := by
  intro ε hε
  obtain ⟨C,hC,hTail⟩ := h ε hε
  refine ⟨max 2 (q*C), by linarith [le_max_left (2 : ℝ) (q*C)], fun t => ?_⟩
  have hSet : MeasurableSet {L | ε*t^2 + max 2 (q*C) < |parabolicResidual 0 t L|} :=
    measurableSet_lt measurable_const (measurable_parabolicResidual 0 t).abs
  rw [Measure.map_apply (measurable_parabolicRescale _) hSet]
  apply (measure_mono (t :=
    {L | ε*(q^3/Real.sqrt 2)*(q⁻¹ ^ 2*t)^2+C <
      |curvedResidual (q^3/Real.sqrt 2) 0 (q⁻¹ ^ 2*t) L|}) ?_).trans (hTail _)
  intro L hL
  change ε*t^2 + max 2 (q*C) < |parabolicResidual 0 t (parabolicRescale q⁻¹ L)| at hL
  rw [← zero_div q, normalize_residual hq.ne', abs_mul, abs_of_pos hq] at hL
  change ε*(q^3/Real.sqrt 2)*(q⁻¹ ^ 2*t)^2+C <
    |curvedResidual (q^3/Real.sqrt 2) 0 (q⁻¹ ^ 2*t) L|
  apply (mul_lt_mul_iff_right₀ hq).mp
  rw [show q*(ε*(q^3/Real.sqrt 2)*(q⁻¹ ^ 2*t)^2+C) =
      ε*t^2/Real.sqrt 2+q*C by field_simp [hq.ne']]
  refine (add_le_add ?_ (le_max_right _ _)).trans_lt hL
  exact div_le_self (mul_nonneg hε.le (sq_nonneg t)) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem sublinearTails_normalize {q slope : ℝ} (hq : 0 < q) {μ : Measure Ensemble}
    (h : HasSublinearTails μ (curvedResidual (q^3/Real.sqrt 2) slope)) :
    HasSublinearTails (μ.map (parabolicRescale q⁻¹)) (parabolicResidual (slope/q)) := by
  intro ε hε
  let δ := min ε (q*ε)
  have hδ : 0 < δ := lt_min hε (mul_pos hq hε)
  obtain ⟨C,hC,hTail⟩ := h δ hδ
  refine ⟨max 2 (q*C), by linarith [le_max_left (2 : ℝ) (q*C)], fun t => ?_⟩
  have hSet : MeasurableSet {L | ε*|t|+max 2 (q*C) < |parabolicResidual (slope/q) t L|} :=
    measurableSet_lt measurable_const (measurable_parabolicResidual (slope/q) t).abs
  rw [Measure.map_apply (measurable_parabolicRescale _) hSet]
  refine (measure_mono (t :=
    {L | δ*|q⁻¹ ^ 2*t|+C < |curvedResidual (q^3/Real.sqrt 2) slope (q⁻¹ ^ 2*t) L|}) ?_).trans
    ((hTail _).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  intro L hL
  change ε*|t|+max 2 (q*C) < |parabolicResidual (slope/q) t (parabolicRescale q⁻¹ L)| at hL
  rw [normalize_residual hq.ne', abs_mul, abs_of_pos hq] at hL
  change δ*|q⁻¹ ^ 2*t|+C < |curvedResidual (q^3/Real.sqrt 2) slope (q⁻¹ ^ 2*t) L|
  apply (mul_lt_mul_iff_right₀ hq).mp
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), show q*(δ*(q⁻¹ ^ 2*|t|)+C) =
      δ/q*|t|+q*C by field_simp [hq.ne']]
  refine (add_le_add ?_ (le_max_right _ _)).trans_lt hL
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (div_le_iff₀ hq).mpr (by rw [mul_comm]; exact min_le_right _ _)

private theorem rescale_affineLaw {q : ℝ} (hq : q ≠ 0) {μ : Measure Ensemble}
    (h : HasIndependentAffineAiryShift (μ.map (parabolicRescale q⁻¹))) :
    HasRescaledIndependentAffineAiryShift q μ := by
  obtain ⟨A,hA,ν,hLaw⟩ := h
  let f (x : ℝ × ℝ) := (q*x.1, q⁻¹*x.2)
  have hf : Measurable f := (measurable_const.mul measurable_fst).prodMk
    (measurable_const.mul measurable_snd)
  refine ⟨A,hA,ν.map f,?_⟩
  have hRec : (μ.map (parabolicRescale q⁻¹)).map (parabolicRescale q) = μ := by
    rw [Measure.map_map (measurable_parabolicRescale _) (measurable_parabolicRescale _)]
    rw [show parabolicRescale q ∘ parabolicRescale q⁻¹ = id from
      funext (parabolicRescale_inv_apply hq), Measure.map_id]
  have hs : ((A : Measure Ensemble).prod (ν.map f : Measure (ℝ × ℝ))) =
      ((A : Measure Ensemble).prod (ν : Measure (ℝ × ℝ))).map (Prod.map id f) := by
    change ((A : Measure Ensemble).prod ((ν : Measure (ℝ × ℝ)).map f)) = _
    rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  rw [← hRec, hLaw, hs, Measure.map_map (measurable_parabolicRescale _)
    measurable_affineParabolicAiry, Measure.map_map (measurable_rescaledAffineParabolicAiry q)
    (measurable_id.prodMap hf)]
  congr 1
  funext z i
  ext t
  simp only [Function.comp_apply, parabolicRescale_apply, rescaledAffineParabolicAiry,
    show Prod.map id f z = (z.1, f z.2) from rfl,
    affineShift_apply, parabolicAiryWithSlope, affineParabolicAiry,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.id_apply,
    ContinuousMap.const_apply, zero_mul, add_zero, f]
  field_simp [hq]
  ring

private theorem rescale_slopeLaw {q slope : ℝ} (hq : q ≠ 0) {μ : Measure Ensemble}
    (h : HasIndependentAiryShiftAtSlope (μ.map (parabolicRescale q⁻¹)) (slope/q)) :
    HasRescaledIndependentAiryShiftAtSlope q slope μ := by
  obtain ⟨A,hA,ν,hLaw⟩ := h
  let f (x : ℝ) := q⁻¹*x
  have hf : Measurable f := measurable_const.mul measurable_id
  refine ⟨A,hA,ν.map f,?_⟩
  have hRec : (μ.map (parabolicRescale q⁻¹)).map (parabolicRescale q) = μ := by
    rw [Measure.map_map (measurable_parabolicRescale _) (measurable_parabolicRescale _)]
    rw [show parabolicRescale q ∘ parabolicRescale q⁻¹ = id from
      funext (parabolicRescale_inv_apply hq), Measure.map_id]
  have hs : ((A : Measure Ensemble).prod (ν.map f : Measure ℝ)) =
      ((A : Measure Ensemble).prod (ν : Measure ℝ)).map (Prod.map id f) := by
    change ((A : Measure Ensemble).prod ((ν : Measure ℝ).map f)) = _
    rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  rw [← hRec, hLaw, hs, Measure.map_map (measurable_parabolicRescale _)
    (measurable_parabolicAiryWithSlope (slope/q)),
    Measure.map_map (measurable_rescaledParabolicAiryWithSlope q slope)
    (measurable_id.prodMap hf)]
  congr 1
  funext z i
  ext t
  simp only [Function.comp_apply, parabolicRescale_apply, rescaledParabolicAiryWithSlope,
    rescaledAffineParabolicAiry, show Prod.map id f z = (z.1, f z.2) from rfl, affineShift_apply,
    parabolicAiryWithSlope, affineParabolicAiry, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, ContinuousMap.id_apply, ContinuousMap.const_apply, zero_mul, add_zero, f]
  field_simp [hq]
  ring

/-- Corollary 2.11(1), reduced to Theorem 2.9 as in Section 3.7. -/
theorem characterization_atCurvature_of_strongCharacterization
    (hStrong : StrongCharacterization) (μ : ProbabilityMeasure Ensemble)
    {σ : ℝ} (hσ : 0 < σ) (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hDecay : HasCurvedParabolicDecay σ (μ : Measure Ensemble)) :
    HasRescaledIndependentAffineAiryShift (curvatureScale σ) (μ : Measure Ensemble) := by
  let q := curvatureScale σ
  have hq : 0 < q := curvatureScale_pos hσ
  let μ' := μ.map (parabolicRescale q⁻¹)
  have hGibbs' : HasBrownianGibbs 1 (μ' : Measure Ensemble) :=
    hGibbs.parabolic_rescale (inv_pos.mpr hq)
  have hDecay' : HasParabolicDecay (μ' : Measure Ensemble) := by
    apply parabolicDecay_normalize hq
    rwa [curvatureScale_curvature hσ]
  exact rescale_affineLaw hq.ne' (hStrong μ' hGibbs' hDecay')

/-- Corollary 2.11(2) at the original curvature and prescribed slope. -/
theorem characterization_atCurvatureAndSlope_of_strongCharacterization
    (hStrong : StrongCharacterization) (μ : ProbabilityMeasure Ensemble)
    {σ : ℝ} (hσ : 0 < σ) (slope : ℝ) (hGibbs : HasBrownianGibbs 1 (μ : Measure Ensemble))
    (hTail : HasSublinearTails (μ : Measure Ensemble) (curvedResidual σ slope)) :
    HasRescaledIndependentAiryShiftAtSlope (curvatureScale σ) slope (μ : Measure Ensemble) := by
  let q := curvatureScale σ
  have hq : 0 < q := curvatureScale_pos hσ
  let μ' := μ.map (parabolicRescale q⁻¹)
  have hGibbs' : HasBrownianGibbs 1 (μ' : Measure Ensemble) :=
    hGibbs.parabolic_rescale (inv_pos.mpr hq)
  have hTail' : HasSublinearTails (μ' : Measure Ensemble) (parabolicResidual (slope/q)) := by
    apply sublinearTails_normalize hq
    rwa [curvatureScale_curvature hσ]
  exact rescale_slopeLaw hq.ne'
    (characterization_atSlope_of_strongCharacterization hStrong μ' (slope/q) hGibbs' hTail')

end

end AggarwalHuang
