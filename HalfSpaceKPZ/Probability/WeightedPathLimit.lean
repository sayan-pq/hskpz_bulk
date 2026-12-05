module

public import HalfSpaceKPZ.Probability.ConditionedPathLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Weak limits of bounded weighted paths on a common reference space -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- Push forward a finite reference measure after applying a weight
bounded by one. -/
@[expose] def boundedDensityMappedFiniteMeasure {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] (ν : Measure Ω) [IsFiniteMeasure ν] (W : Ω → ℝ≥0∞) (hW : ∀ x, W x ≤ 1)
    (F : Ω → Y) : FiniteMeasure Y := by
  have hFinite : IsFiniteMeasure (ν.withDensity W) := isFiniteMeasure_withDensity <|
    ne_top_of_le_ne_top (by simp) (lintegral_mono hW : (∫⁻ x, W x ∂ν) ≤ ∫⁻ _ : Ω, (1:ℝ≥0∞) ∂ν)
  exact ⟨(ν.withDensity W).map F,inferInstance⟩

theorem boundedDensityMappedFiniteMeasure_toMeasure {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] (ν : Measure Ω) [IsFiniteMeasure ν] (W : Ω → ℝ≥0∞) (hW : ∀ x, W x ≤ 1)
    (F : Ω → Y) : (boundedDensityMappedFiniteMeasure ν W hW F).toMeasure = (ν.withDensity W).map F := rfl

/-- Almost-sure convergence of the bounded weights and their reference
paths gives weak convergence of the normalized weighted laws. -/
theorem tendsto_boundedDensityMappedFiniteMeasure_normalize
    {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [Nonempty Y]
    (ν : Measure Ω) [IsFiniteMeasure ν] (F : ℕ → Ω → Y) (F₀ : Ω → Y)
    (mF : ∀ n, Measurable (F n)) (mF₀ : Measurable F₀)
    {W : ℕ → Ω → ℝ≥0∞} {W₀ : Ω → ℝ≥0∞}
    (mW : ∀ n, Measurable (W n)) (mW₀ : Measurable W₀)
    (hW : ∀ n x, W n x ≤ 1) (hW₀ : ∀ x, W₀ x ≤ 1)
    (hMass : (∫⁻ x, W₀ x ∂ν) ≠ 0)
    (hPath : ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n x) atTop (𝓝 (F₀ x)))
    (hWeight : ∀ᵐ x ∂ν, Tendsto (fun n ↦ W n x) atTop (𝓝 (W₀ x))) :
    Tendsto (fun n ↦ (boundedDensityMappedFiniteMeasure ν (W n) (hW n) (F n)).normalize) atTop
      (𝓝 (boundedDensityMappedFiniteMeasure ν W₀ hW₀ F₀).normalize) := by
  let P (n : ℕ) := boundedDensityMappedFiniteMeasure ν (W n) (hW n) (F n)
  let P₀ := boundedDensityMappedFiniteMeasure ν W₀ hW₀ F₀
  have hP₀ : P₀ ≠ 0 := by
    intro h0
    have hU := congrArg (fun M : FiniteMeasure Y ↦ M.toMeasure univ) h0
    change ((ν.withDensity W₀).map F₀) univ = 0 at hU
    rw [Measure.map_apply mF₀ MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hU
    exact hMass hU
  apply FiniteMeasure.tendsto_normalize_of_tendsto _ hP₀
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hTop {U : Ω → ℝ≥0∞} (hU : ∀ x, U x ≤ 1) (x : Ω) : U x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hU x)
  have hEq {U : Ω → ℝ≥0∞} {G : Ω → Y} (hU : ∀ x, U x ≤ 1) (mU : Measurable U) (mG : Measurable G) :
      (∫ y, g y ∂(boundedDensityMappedFiniteMeasure ν U hU G).toMeasure) = ∫ x, (U x).toReal*g (G x) ∂ν := by
    have mg : Measurable (fun y : Y ↦ g y) := g.measurable
    rw [boundedDensityMappedFiniteMeasure_toMeasure,integral_map mG.aemeasurable mg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul mU (ae_of_all _ fun x ↦ (hTop hU x).lt_top)]
    rfl
  change Tendsto (fun n ↦ ∫ y, g y ∂(P n).toMeasure) atTop (𝓝 (∫ y, g y ∂P₀.toMeasure))
  simp only [P,P₀,hEq (hW _) (mW _) (mF _),hEq hW₀ mW₀ mF₀]
  refine tendsto_integral_filter_of_dominated_convergence (μ := ν) (fun _ ↦ ‖g‖)
    (Eventually.of_forall fun n ↦ ((mW n).ennreal_toReal.mul
      ((show Measurable (fun y : Y ↦ g y) from g.measurable).comp (mF n))).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_) (integrable_const _) ?_
  · have hm : (W n x).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hW n x)
    rw [norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) hm |>.trans (g.norm_coe_le_norm _)
  · filter_upwards [hPath,hWeight] with x hx hWx
    exact ((ENNReal.continuousAt_toReal (hTop hW₀ x)).tendsto.comp hWx).mul
      (g.continuous.continuousAt.tendsto.comp hx)

end HalfSpaceKPZ
