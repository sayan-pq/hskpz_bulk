import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import AHPortCompat
import SixVertexJams.BrownianGibbsCylinders
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded continuous tests for the Brownian Gibbs property

The two joint laws of the exterior evaluations and the interior block
are determined by bounded continuous tests. The resulting cylinder
identities imply the integrated Brownian Gibbs property.
-/

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction ProbabilityTheory

noncomputable section

def avoidanceKernel (diffusion a b : ℝ) (k m : ℕ) : Kernel Ensemble (Block m) where
  toFun := avoidanceBlockMeasure diffusion a b k m
  measurable' := (exterior_measurable_avoidanceBlockKernel diffusion a b k m).mono
    (exteriorSigma_le k m a b) le_rfl

instance avoidanceKernel_isFinite (diffusion a b : ℝ) (k m : ℕ) :
    IsFiniteKernel (avoidanceKernel diffusion a b k m) := by
  refine ⟨1, ENNReal.one_lt_top, fun L => ?_⟩
  let μ := blockBridgeMeasure diffusion a b k m L
  let A : Set (Block m) := {Z | AcceptsBlock a b k m L Z}
  change ((μ A)⁻¹ • μ.restrict A) univ ≤ 1
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  by_cases h : μ A = 0
  · rw [h, mul_zero]
    exact zero_le_one
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem continuous_exteriorEvaluations {a b : ℝ} {k m : ℕ}
    (I : Finset (ExteriorIndex k m a b)) : Continuous (exteriorEvaluations I) :=
  continuous_pi fun i => (continuous_eval_const _).comp (continuous_apply i.val.val.1)

theorem continuous_extractBlock (a b : ℝ) (k m : ℕ) : Continuous (extractBlock a b k m) :=
  continuous_pi fun i => (ContinuousMap.continuous_precomp (physicalTime a b)).comp
    (continuous_apply (k + i.val))

/-- The exact continuous test formulation used in the last step of
Proposition 6.5. The test can jointly depend on a finite list of exterior
coordinates and the continuously interpolated block. -/
def HasBrownianGibbsTestIntegrals (diffusion : ℝ) (μ : ProbabilityMeasure Ensemble) : Prop :=
  ∀ (a b : ℝ) (k m : ℕ), a < b → ∀ (I : Finset (ExteriorIndex k m a b))
    (ψ : ((I → ℝ) × Block m) →ᵇ ℝ),
    (∫ L, ψ (exteriorEvaluations I L, extractBlock a b k m L) ∂(μ : Measure Ensemble)) =
      ∫ L, (∫ z, ψ (exteriorEvaluations I L, z) ∂avoidanceBlockMeasure diffusion a b k m L)
        ∂(μ : Measure Ensemble)

set_option maxHeartbeats 1800000 in
theorem hasBrownianGibbs_of_continuous_test_integrals {diffusion : ℝ}
    (hd : 0 < diffusion) {μ : ProbabilityMeasure Ensemble}
    (hOrder : ∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L)
    (hTest : HasBrownianGibbsTestIntegrals diffusion μ) :
    HasBrownianGibbs diffusion (μ : Measure Ensemble) := by
  apply hasBrownianGibbs_of_exterior_cylinders hd hOrder
  intro a b k m hab E hE F hF
  obtain ⟨I, B, hB, rfl⟩ := hE
  let x := exteriorEvaluations I
  let y := extractBlock a b k m
  let e (L : Ensemble) := (x L, y L)
  let f (z : Ensemble × Block m) := (x z.1, z.2)
  have hx : Measurable x := (continuous_exteriorEvaluations I).measurable
  have hy : Measurable y := measurable_extractBlock a b k m
  have he : Measurable e := hx.prodMk hy
  have hf : Measurable f := (hx.comp measurable_fst).prodMk measurable_snd
  let κ := avoidanceKernel diffusion a b k m
  let D := (μ : Measure Ensemble) ⊗ₘ κ
  have hκ : ∀ᵐ L ∂(μ : Measure Ensemble), κ L univ = 1 := by
    filter_upwards [hOrder] with L hL
    have ha := blockBridgeMeasure_acceptance_pos hd hab k m L hL
    exact (avoidanceBlockMeasure_isProbability diffusion a b k m L ha).measure_univ
  letI : IsProbabilityMeasure D := by
    constructor
    unfold D
    rw [Measure.compProd_apply MeasurableSet.univ]
    simp only [Set.preimage_univ]
    rw [lintegral_congr_ae hκ]
    simp
  let p := μ.map e
  let q : ProbabilityMeasure ((I → ℝ) × Block m) :=
    ⟨D.map f, Measure.isProbabilityMeasure_map hf.aemeasurable⟩
  have hInt (ψ : ((I → ℝ) × Block m) →ᵇ ℝ) :
      (∫ z, ψ z ∂(p : Measure ((I → ℝ) × Block m))) =
        ∫ z, ψ z ∂(q : Measure ((I → ℝ) × Block m)) := by
    change (∫ z, ψ z ∂((μ : Measure Ensemble).map e)) = ∫ z, ψ z ∂D.map f
    rw [integral_map he.aemeasurable ψ.continuous.measurable.aestronglyMeasurable,
      integral_map hf.aemeasurable ψ.continuous.measurable.aestronglyMeasurable]
    have hBdd : Integrable (fun z => ψ (f z)) D := by
      apply (integrable_const ‖ψ‖).mono' (ψ.continuous.measurable.comp hf).aestronglyMeasurable
      exact Eventually.of_forall fun z => ψ.norm_coe_le_norm (f z)
    rw [Measure.integral_compProd hBdd]
    exact hTest a b k m hab I ψ
  have hpq : p = q := by
    apply tendsto_nhds_unique (f := fun _ : ℕ => p) (l := atTop) tendsto_const_nhds
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro ψ
    rw [hInt ψ]
    exact tendsto_const_nhds
  have hMeq := congrArg (fun p : ProbabilityMeasure ((I → ℝ) × Block m) =>
    (p : Measure ((I → ℝ) × Block m)) (B ×ˢ F)) hpq
  change ((μ : Measure Ensemble).map e) (B ×ˢ F) = (D.map f) (B ×ˢ F) at hMeq
  rw [Measure.map_apply he (hB.prod hF), Measure.map_apply hf (hB.prod hF)] at hMeq
  have hLeft : e ⁻¹' (B ×ˢ F) = x ⁻¹' B ∩ y ⁻¹' F := by rfl
  have hRight : f ⁻¹' (B ×ˢ F) = (x ⁻¹' B) ×ˢ F := by rfl
  rw [hLeft, hRight, Measure.compProd_apply_prod (hx hB) hF] at hMeq
  exact hMeq

end

end SixVertexJams.LineEnsemble
