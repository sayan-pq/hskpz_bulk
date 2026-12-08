import AHPortCompat
import AggarwalHuang.AffineMixtureTower
import AggarwalHuang.BoundaryRecentering
import AggarwalHuang.Characterization
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The independent affine mixture in Section 20.1

The conditional limits in (20.9) and convergence of the exterior affine
coefficients give the product law of the recentered ensemble and the
limiting coefficients. Finite evaluation cylinders determine the law
of the continuous ensemble.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

def finiteEval {k : ℕ} (sites : Fin k → ℕ × ℝ) (L : Ensemble) : Fin k → ℝ :=
  fun i => L (sites i).1 (sites i).2

theorem measurable_finiteEval {k : ℕ} (sites : Fin k → ℕ × ℝ) : Measurable (finiteEval sites) :=
  Measurable.of_eval fun i => measurable_eval (sites i).1 (sites i).2

private def rationalEval (L : Ensemble) (s : ℕ × ℚ) : ℝ := L s.1 s.2

private theorem measurableEmbedding_rationalEval : MeasurableEmbedding rationalEval := by
  letI : PolishSpace Probe.ContinuousPath := by infer_instance
  have hEval : Measurable rationalEval :=
    Measurable.of_eval fun s => measurable_eval s.1 s.2
  apply hEval.measurableEmbedding
  intro x y h
  funext i
  ext t
  exact Rat.denseRange_cast.induction_on t (isClosed_eq (x i).continuous (y i).continuous)
    (fun q => congrFun h (i, q))

private def closedEvalCylinders : Set (Set Ensemble) :=
  {s | ∃ (k : ℕ) (sites : Fin k → ℕ × ℝ) (K : Set (Fin k → ℝ)),
    IsClosed K ∧ s = finiteEval sites ⁻¹' K}

private theorem univ_mem_closedEvalCylinders : univ ∈ closedEvalCylinders := by
  exact ⟨1, fun _ => (0, 0), univ, isClosed_univ, preimage_univ.symm⟩

private theorem isPiSystem_closedEvalCylinders : IsPiSystem closedEvalCylinders := by
  intro s hs t ht _
  rcases hs with ⟨k, a, K, hK, rfl⟩
  rcases ht with ⟨l, b, H, hH, rfl⟩
  let p (z : Fin (k + l) → ℝ) (i : Fin k) := z (Fin.castAdd l i)
  let q (z : Fin (k + l) → ℝ) (i : Fin l) := z (Fin.natAdd k i)
  have hp : Continuous p := continuous_pi fun i => continuous_apply (Fin.castAdd l i)
  have hq : Continuous q := continuous_pi fun i => continuous_apply (Fin.natAdd k i)
  refine ⟨k+l, Fin.addCases a b, p ⁻¹' K ∩ q ⁻¹' H, (hK.preimage hp).inter (hH.preimage hq), ?_⟩
  have hPa (L : Ensemble) : p (finiteEval (Fin.addCases a b) L) = finiteEval a L := by
    funext i
    simp [p, finiteEval]
  have hQb (L : Ensemble) : q (finiteEval (Fin.addCases a b) L) = finiteEval b L := by
    funext i
    simp [q, finiteEval]
  ext L
  simp [hPa, hQb]

private theorem generateFrom_closedEvalCylinders :
    MeasurableSpace.generateFrom closedEvalCylinders = (inferInstance : MeasurableSpace Ensemble) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨k, sites, K, hK, rfl⟩
    exact measurable_finiteEval sites hK.measurableSet
  · rw [← measurableEmbedding_rationalEval.comap_eq, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro s
    rw [MeasurableSpace.comap_comp, BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed,
      MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro v ⟨K, hK, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    let p : (Fin 1 → ℝ) → ℝ := fun z => z 0
    exact ⟨1, fun _ => (s.1, (s.2 : ℝ)), p ⁻¹' K, IsClosed.preimage (continuous_apply 0) hK, rfl⟩

/-- Finite evaluation laws, jointly with a second variable, determine the
joint measure involving an entire continuous ensemble. -/
theorem measure_eq_of_finiteEval_prodMap {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure (Ensemble × Y)} [IsFiniteMeasure μ]
    (h : ∀ (k : ℕ) (sites : Fin k → ℕ × ℝ),
      μ.map (Prod.map (finiteEval sites) id) = ν.map (Prod.map (finiteEval sites) id)) :
    μ = ν := by
  have hSpan : IsCountablySpanning closedEvalCylinders :=
    ⟨fun _ => univ, fun _ => univ_mem_closedEvalCylinders, iUnion_const _⟩
  have hRect {s : Set Ensemble} (hs : s ∈ closedEvalCylinders) {t : Set Y} (ht : MeasurableSet t) :
      μ (s ×ˢ t) = ν (s ×ˢ t) := by
    rcases hs with ⟨k, sites, K, hK, rfl⟩
    have hm := (measurable_finiteEval sites).prodMap (measurable_id (α := Y))
    have hKt := hK.measurableSet.prod ht
    have he := congrArg (fun η : Measure ((Fin k → ℝ) × Y) => η (K ×ˢ t)) (h k sites)
    have hpre : Prod.map (finiteEval sites) (id : Y → Y) ⁻¹' (K ×ˢ t) =
        (finiteEval sites ⁻¹' K) ×ˢ t := rfl
    rwa [Measure.map_apply hm hKt, Measure.map_apply hm hKt, hpre] at he
  apply ext_of_generate_finite _ (generateFrom_eq_prod generateFrom_closedEvalCylinders
    MeasurableSpace.generateFrom_measurableSet hSpan isCountablySpanning_measurableSet).symm
    (isPiSystem_closedEvalCylinders.prod MeasurableSpace.isPiSystem_measurableSet)
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact hRect hs ht
  · simpa using hRect univ_mem_closedEvalCylinders (MeasurableSet.univ (α := Y))

/-- The slope and intercept extracted from an exterior pair of endpoints. -/
def boundaryCoefficients (m : ℕ) (T : ℝ) (L : Ensemble) : ℝ × ℝ :=
  (boundarySlope m T L, boundaryIntercept m T L)

theorem measurable_boundaryCoefficients_exterior (m : ℕ) (T : ℝ) :
    Measurable[exteriorSigma 0 m (-T) T] (boundaryCoefficients m T) :=
  (measurable_boundarySlope_exterior m T).prodMk (measurable_boundaryIntercept_exterior m T)

/-- Equation (20.9) in its integrated form. The test consists of finitely
many point evaluations followed by any bounded continuous function. -/
def HasConditionalRecenteringLimit (μ S : Measure Ensemble) (m : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (sites : Fin k → ℕ × ℝ) (f : (Fin k → ℝ) →ᵇ ℝ),
    Tendsto (fun n => ∫ L, ‖μ[(fun L => f (finiteEval sites (boundaryRecenter (m n) (T n) L))) |
        exteriorSigma 0 (m n) (-T n) (T n)] L - (∫ L', f (finiteEval sites L') ∂S)‖ ∂μ)
      atTop (𝓝 0)

private theorem measurable_affineShift_joint :
    Measurable (fun z : Ensemble × (ℝ × ℝ) => affineShift z.2.1 z.2.2 z.1) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun z : Ensemble × (ℝ × ℝ) => z.1 i +
    (z.2.1 • ContinuousMap.id ℝ + ContinuousMap.const ℝ z.2.2))
  exact ((measurable_pi_apply i).comp measurable_fst).add
    (((measurable_fst.comp measurable_snd).smul measurable_const).add
      (ContinuousMap.continuous_const'.measurable.comp (measurable_snd.comp measurable_snd)))

/-- The tower argument yields the independent product of the scaled Airy
law and the limiting coefficients, before reintroducing the affine shift. -/
theorem recenteredLaw_prod_of_conditionalLimit
    {μ S : Measure Ensemble} [IsProbabilityMeasure μ] [IsProbabilityMeasure S]
    {m : ℕ → ℕ} {T : ℕ → ℝ} {a : Ensemble → ℝ × ℝ}
    (ha : Measurable a)
    (hCoeff : ∀ᵐ L ∂μ, Tendsto (fun n => boundaryCoefficients (m n) (T n) L) atTop (𝓝 (a L)))
    (hCond : HasConditionalRecenteringLimit μ S m T) :
    μ.map (fun L => (affineShift (-(a L).1) (-(a L).2) L, a L)) = S.prod (μ.map a) := by
  let R (L : Ensemble) := affineShift (-(a L).1) (-(a L).2) L
  have hR : Measurable R := measurable_affineShift_joint.comp
    (measurable_id.prodMk ((measurable_fst.comp ha).neg.prodMk (measurable_snd.comp ha).neg))
  apply measure_eq_of_finiteEval_prodMap
  intro k sites
  have hEval := measurable_finiteEval sites
  have hGraph : Measurable (fun L => (finiteEval sites (R L), a L)) := (hEval.comp hR).prodMk ha
  rw [Measure.map_map (hEval.prodMap measurable_id) (hR.prodMk ha),
    ← Measure.map_prod_map _ _ hEval measurable_id, Measure.map_id]
  change μ.map (fun L => (finiteEval sites (R L), a L)) =
    (S.map (finiteEval sites)).prod (μ.map a)
  apply measure_eq_of_integral_mul_tests
  intro f g
  have hLeft : AEStronglyMeasurable (fun z : (Fin k → ℝ) × (ℝ × ℝ) => f z.1 * g z.2)
      (μ.map (fun L => (finiteEval sites (R L), a L))) :=
    ((f.continuous.measurable.comp measurable_fst).mul
      (g.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  rw [integral_map hGraph.aemeasurable hLeft, integral_prod_mul,
    integral_map ha.aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hEval.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hEvalLim : ∀ᵐ L ∂μ, Tendsto (fun n => finiteEval sites (boundaryRecenter (m n) (T n) L))
      atTop (𝓝 (finiteEval sites (R L))) := by
    filter_upwards [hCoeff] with L hL
    apply tendsto_pi_nhds.mpr
    intro i
    have hl := (continuous_fst.tendsto _).comp hL
    have hc := (continuous_snd.tendsto _).comp hL
    simp only [finiteEval, boundaryRecenter, R, affineShift_apply, Function.comp_def] at *
    exact tendsto_const_nhds.add ((hl.neg.mul_const _).add hc.neg)
  exact tendsto_integral_mul_of_condExp_L1 (fun n => exteriorSigma_le 0 (m n) (-T n) (T n))
    (fun n => hEval.comp (measurable_boundaryRecenter _ _))
    (fun n => measurable_boundaryCoefficients_exterior _ _)
    hEvalLim hCoeff f g _ (hCond k sites f)

/-- The diffusion-one scaled parabolic Airy sample in Definition 2.4. -/
def scaledParabolicAiry (L : Ensemble) : Ensemble := affineParabolicAiry (L, (0, 0))

theorem measurable_scaledParabolicAiry : Measurable scaledParabolicAiry :=
  measurable_affineParabolicAiry.comp (measurable_id.prodMk measurable_const)

/-- The conclusion of Proposition 3.20 follows from the conditional Airy
limit and convergence of the affine coefficients. -/
theorem independentAffineAiryShift_of_conditionalRecenteringLimit
    {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {m : ℕ → ℕ} {T : ℕ → ℝ} {a : Ensemble → ℝ × ℝ}
    (ha : Measurable a)
    (hCoeff : ∀ᵐ L ∂μ, Tendsto (fun n => boundaryCoefficients (m n) (T n) L) atTop (𝓝 (a L)))
    (hCond : HasConditionalRecenteringLimit μ ((A : Measure Ensemble).map scaledParabolicAiry) m T) :
    HasIndependentAffineAiryShift μ := by
  let ν : ProbabilityMeasure (ℝ × ℝ) := ⟨μ.map a, Measure.isProbabilityMeasure_map ha.aemeasurable⟩
  letI : IsProbabilityMeasure ((A : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  have hJoint := recenteredLaw_prod_of_conditionalLimit ha hCoeff hCond
  let rebuild (z : Ensemble × (ℝ × ℝ)) := affineShift z.2.1 z.2.2 z.1
  have hGraph : Measurable (fun L => (affineShift (-(a L).1) (-(a L).2) L, a L)) :=
    (measurable_affineShift_joint.comp
      (measurable_id.prodMk ((measurable_fst.comp ha).neg.prodMk (measurable_snd.comp ha).neg))).prodMk ha
  have h := congrArg (fun Q : Measure (Ensemble × (ℝ × ℝ)) => Q.map rebuild) hJoint
  have hProd := Measure.map_prod_map (A : Measure Ensemble) (μ.map a)
    measurable_scaledParabolicAiry measurable_id
  rw [Measure.map_id] at hProd
  rw [Measure.map_map measurable_affineShift_joint hGraph, hProd,
    Measure.map_map measurable_affineShift_joint
      (measurable_scaledParabolicAiry.prodMap measurable_id)] at h
  have hRecover :
      rebuild ∘ (fun L => (affineShift (-(a L).1) (-(a L).2) L, a L)) = id := by
    funext L
    simp [rebuild, affineShift_comp]
  have hRebuild : rebuild ∘ Prod.map scaledParabolicAiry id = affineParabolicAiry := by
    funext z
    funext i
    ext t
    change affineShift z.2.1 z.2.2 (scaledParabolicAiry z.1) i t = affineParabolicAiry z i t
    simp only [affineShift_apply, scaledParabolicAiry,
      affineParabolicAiry, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.id_apply, ContinuousMap.const_apply]
    ring
  refine ⟨A, hA, ν, ?_⟩
  rw [hRecover, hRebuild, Measure.map_id] at h
  exact h

end

end AggarwalHuang
