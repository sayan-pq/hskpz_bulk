import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Weak compactness of probability laws on a compact metric space

Positive linear expectation functionals form a closed subset of the
product of their compact coordinate intervals. The Riesz representation
theorem gives the corresponding probability measures.
-/

namespace SixVertexJams

open MeasureTheory Set Filter
open scoped Topology CompactlySupported

noncomputable section

variable (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private abbrev Test := C_c(X, ℝ)

private def asTest (f : C(X, ℝ)) : Test X := ⟨f, HasCompactSupport.of_compactSpace f⟩

private def oneTest : Test X := asTest X (ContinuousMap.const X 1)

private abbrev Coordinates := (f : Test X) → Icc (-‖f.toContinuousMap‖) ‖f.toContinuousMap‖

private def admissibleCoordinates (a : Coordinates X) : Prop :=
  (a (oneTest X) : ℝ) = 1 ∧
  (∀ f g : Test X, (a (f + g) : ℝ) = (a f : ℝ) + (a g : ℝ)) ∧
  (∀ (t : ℝ) (f : Test X), (a (t • f) : ℝ) = t * (a f : ℝ)) ∧
  (∀ f g : Test X, f ≤ g → (a f : ℝ) ≤ a g)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem isClosed_admissibleCoordinates :
    IsClosed {a : Coordinates X | admissibleCoordinates X a} := by
  have h (f : Test X) : Continuous (fun a : Coordinates X => (a f : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply f)
  have hOne : IsClosed {a : Coordinates X | (a (oneTest X) : ℝ) = 1} :=
    isClosed_eq (h _) continuous_const
  have hAdd : IsClosed (⋂ f : Test X, ⋂ g : Test X,
      {a : Coordinates X | (a (f + g) : ℝ) = (a f : ℝ) + (a g : ℝ)}) :=
    isClosed_iInter fun f => isClosed_iInter fun g => isClosed_eq (h _) ((h f).add (h g))
  have hSmul : IsClosed (⋂ t : ℝ, ⋂ f : Test X,
      {a : Coordinates X | (a (t • f) : ℝ) = t * (a f : ℝ)}) :=
    isClosed_iInter fun t => isClosed_iInter fun f => isClosed_eq (h _) (continuous_const.mul (h f))
  have hOrder : IsClosed (⋂ f : Test X, ⋂ g : Test X, ⋂ (_ : f ≤ g),
      {a : Coordinates X | (a f : ℝ) ≤ (a g : ℝ)}) :=
    isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_le (h f) (h g)
  simpa only [Set.setOf_and, ← Set.setOf_forall, admissibleCoordinates, Set.setOf_mem_eq,
    Set.mem_setOf_eq, Set.mem_iInter] using hOne.inter (hAdd.inter (hSmul.inter hOrder))

private def coordinatePositiveMap (a : {a : Coordinates X // admissibleCoordinates X a}) :
    Test X →ₚ[ℝ] ℝ where
  toFun f := (a.1 f : ℝ)
  map_add' f g := a.2.2.1 f g
  map_smul' t f := a.2.2.2.1 t f
  monotone' := fun f g h => a.2.2.2.2 f g h

private def coordinateProbability (a : {a : Coordinates X // admissibleCoordinates X a}) :
    ProbabilityMeasure X := by
  let Λ := coordinatePositiveMap X a
  let μ := RealRMK.rieszMeasure Λ
  have hOne : Λ (oneTest X) = 1 := a.2.1
  have hf (x : X) : oneTest X x = 1 := rfl
  have hFin : μ univ ≤ 1 := by
    have h := RealRMK.rieszMeasure_le_of_eq_one Λ
      (f := oneTest X) (fun x => by rw [hf]; exact zero_le_one)
      isCompact_univ (fun x _ => hf x)
    rwa [hOne, ENNReal.ofReal_one] at h
  have hEq : μ univ = 1 := by
    have hi := RealRMK.integral_rieszMeasure Λ (oneTest X)
    change (∫ x, oneTest X x ∂μ) = Λ (oneTest X) at hi
    simp_rw [hf, integral_const, smul_eq_mul, mul_one, hOne] at hi
    change (μ univ).toReal = 1 at hi
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hFin), hi, ENNReal.ofReal_one]
  exact ⟨μ, ⟨hEq⟩⟩

private theorem integral_coordinateProbability (a : {a : Coordinates X // admissibleCoordinates X a})
    (f : Test X) :
    (∫ x, f x ∂(coordinateProbability X a : Measure X)) = (a.1 f : ℝ) :=
  RealRMK.integral_rieszMeasure (coordinatePositiveMap X a) f

private theorem continuous_coordinateProbability : Continuous (coordinateProbability X) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : Test X := asTest X f.toContinuousMap
  change Tendsto (fun b => ∫ x, g x ∂(coordinateProbability X b : Measure X))
    (𝓝 a) (𝓝 (∫ x, g x ∂(coordinateProbability X a : Measure X)))
  simp_rw [integral_coordinateProbability]
  exact (continuous_subtype_val.comp ((continuous_apply g).comp continuous_subtype_val)).continuousAt

private def integralCoordinates (μ : ProbabilityMeasure X) : Coordinates X :=
  fun f => ⟨∫ x, f x ∂(μ : Measure X), by
    have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
      (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f.toContinuousMap x)
    rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at h
    exact abs_le.mp h⟩

private theorem admissible_integralCoordinates (μ : ProbabilityMeasure X) :
    admissibleCoordinates X (integralCoordinates X μ) := by
  have hI (f : Test X) : Integrable (fun x => f x) (μ : Measure X) :=
    Continuous.integrable_of_hasCompactSupport f.continuous f.hasCompactSupport
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∫ _ : X, (1 : ℝ) ∂(μ : Measure X)) = 1
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  · intro f g
    exact integral_add (hI f) (hI g)
  · intro t f
    exact integral_const_mul t _
  · intro f g h
    exact integral_mono (hI f) (hI g) h

private theorem coordinateProbability_surjective :
    Function.Surjective (coordinateProbability X) := by
  intro μ
  let a : {a : Coordinates X // admissibleCoordinates X a} :=
    ⟨integralCoordinates X μ, admissible_integralCoordinates X μ⟩
  refine ⟨a, ?_⟩
  apply tendsto_nhds_unique (f := fun _ : ℕ => coordinateProbability X a) (l := atTop) tendsto_const_nhds
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : Test X := asTest X f.toContinuousMap
  change Tendsto (fun _ => ∫ x, g x ∂(coordinateProbability X a : Measure X))
    atTop (𝓝 (∫ x, g x ∂(μ : Measure X)))
  rw [integral_coordinateProbability]
  exact tendsto_const_nhds

theorem isCompact_probabilityMeasure_univ : IsCompact (univ : Set (ProbabilityMeasure X)) := by
  letI (f : Test X) : CompactSpace (Icc (-‖f.toContinuousMap‖) ‖f.toContinuousMap‖) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace {a : Coordinates X // admissibleCoordinates X a} :=
    isCompact_iff_compactSpace.mp ((isClosed_admissibleCoordinates X).isCompact)
  rw [← (coordinateProbability_surjective X).range_eq]
  exact isCompact_range (continuous_coordinateProbability X)

end

end SixVertexJams
