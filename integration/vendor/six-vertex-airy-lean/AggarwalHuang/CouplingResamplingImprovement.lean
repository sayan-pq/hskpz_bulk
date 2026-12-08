import AggarwalHuang.ConditionalRelationCoupling

/-!
# Improving a coupling by conditional resampling

The previous coupling is used only to couple the exterior data.
The new interiors are sampled afresh from their own conditional laws,
which preserves both full marginals.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Composing a kernel with an observed random input is the same as
composing it with the distribution of that input. -/
theorem comap_comp_measure {T X Y : Type*}
    [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure T) (K : Kernel X Y) {f : T → X} (hf : Measurable f) :
    K.comap f hf ∘ₘ ρ = K ∘ₘ (ρ.map f) := by
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),Measure.bind_apply hS K.aemeasurable,
    lintegral_map (K.measurable_coe hS) hf]
  rfl

/-- Averaging a conditional event probability under an invariant
resampling law returns the event's original probability. -/
theorem invariantKernel_event_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Kernel X X) (hInv : K ∘ₘ μ=μ)
    {A : Set X} (hA : MeasurableSet A) : (∫⁻ x,K x A ∂μ)=μ A := by
  rw [← Measure.bind_apply hA K.aemeasurable,hInv]

/-- Conditional coupling improvement with an exact additive defect.
The original marginal laws are invariant under their own resampling kernels. -/
theorem exists_coupling_improved_by_resampling
    {X Y : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (π : ProbabilityMeasure (X × Y))
    (hπL : π.toMeasure.fst=μ.toMeasure) (hπR : π.toMeasure.snd=ν.toMeasure)
    (K : Kernel X X) (J : Kernel Y Y) [IsMarkovKernel K] [IsMarkovKernel J]
    (hInvL : K ∘ₘ μ.toMeasure=μ.toMeasure) (hInvR : J ∘ₘ ν.toMeasure=ν.toMeasure)
    {C : Set (X × Y)} (hC : IsClosed C) {B : Set (X × Y)} (hB : MeasurableSet B)
    (d : X → ℝ≥0∞) (hd : Measurable d)
    (hFinite : (∫⁻ x,d x ∂μ.toMeasure) ≠ ∞)
    (hStep : ∀ᵐ z ∂π.toMeasure, z ∈ B → ∃ γ : ProbabilityMeasure (X × Y),
      γ.toMeasure.fst=K z.1 ∧ γ.toMeasure.snd=J z.2 ∧ γ.toMeasure Cᶜ ≤ d z.1) :
    ∃ γ : ProbabilityMeasure (X × Y),
      γ.toMeasure.fst=μ.toMeasure ∧ γ.toMeasure.snd=ν.toMeasure ∧
        γ.toMeasure Cᶜ ≤ (∫⁻ x,d x ∂μ.toMeasure)+π.toMeasure Bᶜ := by
  let K' : Kernel (X × Y) X := K.comap Prod.fst measurable_fst
  let J' : Kernel (X × Y) Y := J.comap Prod.snd measurable_snd
  let D (z : X × Y) := d z.1+Bᶜ.indicator (fun _ => (1:ℝ≥0∞)) z
  let ε := (∫⁻ x,d x ∂μ.toMeasure)+π.toMeasure Bᶜ
  have hLInt : (∫⁻ z,d z.1 ∂π.toMeasure) = ∫⁻ x,d x ∂μ.toMeasure := by
    rw [← hπL,Measure.fst,lintegral_map hd measurable_fst]
  have hBudget : (∫⁻ z,D z ∂π.toMeasure) ≤ ε := by
    dsimp only [D,ε]
    rw [lintegral_add_left (f := fun z : X × Y => d z.1) (hd.comp measurable_fst),hLInt,
      lintegral_indicator_const hB.compl,one_mul]
  have hε : ε ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hFinite,measure_ne_top _ _⟩
  have hCpl : ∀ᵐ z ∂π.toMeasure, ∃ γ : ProbabilityMeasure (X × Y),
      γ.toMeasure.fst=K' z ∧ γ.toMeasure.snd=J' z ∧ γ.toMeasure Cᶜ ≤ D z := by
    filter_upwards [hStep] with z hz
    by_cases h : z ∈ B
    · obtain ⟨γ,hL,hR,hγ⟩ := hz h
      exact ⟨γ,hL,hR,hγ.trans (le_add_of_nonneg_right zero_le)⟩
    · let γ : ProbabilityMeasure (X × Y) := ⟨(K z.1).prod (J z.2),inferInstance⟩
      have hD : (1:ℝ≥0∞) ≤ D z := by
        dsimp only [D]
        rw [indicator_of_mem h]
        exact le_add_of_nonneg_left zero_le
      refine ⟨γ,Measure.fst_prod,Measure.snd_prod,?_⟩
      exact ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := γ.toMeasure))).trans hD
  obtain ⟨γ,hL,hR,hγ⟩ := exists_mixture_coupling_of_ae π K' J' hC D hε hBudget hCpl
  have hKL : K' ∘ₘ π.toMeasure=μ.toMeasure := by
    rw [comap_comp_measure,← Measure.fst,hπL,hInvL]
  have hJR : J' ∘ₘ π.toMeasure=ν.toMeasure := by
    rw [comap_comp_measure,← Measure.snd,hπR,hInvR]
  exact ⟨γ,hL.trans hKL,hR.trans hJR,hγ⟩

end
end AggarwalHuang
