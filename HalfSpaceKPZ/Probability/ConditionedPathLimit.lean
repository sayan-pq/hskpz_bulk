module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak limits of conditioned paths sampled with a common reference -/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace HalfSpaceKPZ

/-- The finite law of accepted samples after applying the path map. -/
@[expose] noncomputable def restrictedMappedPathMeasure {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (ν : Measure Ω) [IsFiniteMeasure ν] (A : Set Ω) (F : Ω → Y) : FiniteMeasure Y :=
  ⟨(ν.restrict A).map F,inferInstance⟩

/-- Path laws conditioned on varying avoidance events converge if the
paths converge and the acceptance decisions eventually agree almost
surely under a common reference. The limiting event has positive mass. -/
theorem tendsto_restrictedMappedPathMeasure_normalize
    {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [Nonempty Y]
    (ν : Measure Ω) [IsFiniteMeasure ν] (A : ℕ → Set Ω) (A₀ : Set Ω)
    (F : ℕ → Ω → Y) (F₀ : Ω → Y) (mA : ∀ n, MeasurableSet (A n)) (mA₀ : MeasurableSet A₀)
    (mF : ∀ n, Measurable (F n)) (mF₀ : Measurable F₀) (hMass : 0 < ν A₀)
    (hA : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ A₀)
    (hF : ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n x) atTop (𝓝 (F₀ x))) :
    Tendsto (fun n ↦ (restrictedMappedPathMeasure ν (A n) (F n)).normalize) atTop
      (𝓝 (restrictedMappedPathMeasure ν A₀ F₀).normalize) := by
  let P (n : ℕ) := restrictedMappedPathMeasure ν (A n) (F n)
  let Q := restrictedMappedPathMeasure ν A₀ F₀
  have hQ : Q ≠ 0 := by
    intro h0
    have hUniv := congrArg (fun M : FiniteMeasure Y ↦ M.toMeasure univ) h0
    change ((ν.restrict A₀).map F₀) univ = 0 at hUniv
    rw [Measure.map_apply mF₀ MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at hUniv
    exact hMass.ne' hUniv
  apply FiniteMeasure.tendsto_normalize_of_tendsto _ hQ
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let H (n : ℕ) := (A n).indicator (fun x ↦ g (F n x))
  let H₀ := A₀.indicator (fun x ↦ g (F₀ x))
  have hInt (n : ℕ) : (∫ y, g y ∂(P n).toMeasure) = ∫ x, H n x ∂ν := by
    change (∫ y, g y ∂(ν.restrict (A n)).map (F n)) = _
    have mg : Measurable (fun y : Y ↦ g y) := g.measurable
    rw [integral_map (mF n).aemeasurable mg.aestronglyMeasurable,integral_indicator (mA n)]
  have hInt₀ : (∫ y, g y ∂Q.toMeasure) = ∫ x, H₀ x ∂ν := by
    change (∫ y, g y ∂(ν.restrict A₀).map F₀) = _
    have mg : Measurable (fun y : Y ↦ g y) := g.measurable
    rw [integral_map mF₀.aemeasurable mg.aestronglyMeasurable,integral_indicator mA₀]
  change Tendsto (fun n ↦ ∫ y, g y ∂(P n).toMeasure) atTop _
  simp only [hInt,hInt₀]
  refine tendsto_integral_filter_of_dominated_convergence (μ := ν) (F := H) (f := H₀) (fun _ ↦ ‖g‖)
    (Eventually.of_forall fun n ↦ (((g.measurable.comp (mF n)).indicator (mA n))).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_) (integrable_const _) ?_
  · unfold H
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx]
      exact g.norm_coe_le_norm _
    · rw [indicator_of_notMem hx,norm_zero]
      exact norm_nonneg _
  · filter_upwards [hA,hF] with x hx hFx
    by_cases hx₀ : x ∈ A₀
    · rw [show H₀ x = g (F₀ x) from indicator_of_mem hx₀ _]
      refine (g.continuous.continuousAt.tendsto.comp hFx).congr' ?_
      filter_upwards [hx] with n hn
      change g (F n x) = (A n).indicator (fun z ↦ g (F n z)) x
      rw [indicator_of_mem (hn.mpr hx₀)]
    · rw [show H₀ x = 0 from indicator_of_notMem hx₀ _]
      refine (show Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds).congr' ?_
      filter_upwards [hx] with n hn
      change 0 = (A n).indicator (fun z ↦ g (F n z)) x
      rw [indicator_of_notMem (mt hn.mp hx₀)]

end HalfSpaceKPZ
