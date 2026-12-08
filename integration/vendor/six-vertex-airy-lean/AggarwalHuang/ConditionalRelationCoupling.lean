import AggarwalHuang.ClosedRelationCoupling
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Coupling mixtures from pointwise couplings

The conditional coupling is only required to exist almost surely.
The argument integrates the rectangular inequalities.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Marginal probabilities of a rectangle disjoint from the good set
can overlap only in the coupling's failure event. -/
theorem rectangular_bound_of_relation_coupling
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure (X × Y)} [IsProbabilityMeasure π]
    {U : Set X} (hU : MeasurableSet U) {V : Set Y} (hV : MeasurableSet V)
    {C : Set (X × Y)} (hDisj : Disjoint (U ×ˢ V) C)
    {ε : ℝ≥0∞} (hDefect : π Cᶜ ≤ ε) :
    π.fst U + π.snd V ≤ 1+ε := by
  rw [Measure.fst_apply hU,Measure.snd_apply hV,
    ← measure_union_add_inter _ (measurable_snd hV)]
  apply add_le_add ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := π)))
  exact (measure_mono (by
    intro z hz hzC
    exact Set.disjoint_left.mp hDisj hz hzC)).trans hDefect

/-- Integrating the conditional coupling inequalities yields a coupling of
the two mixture laws with the integrated failure probability. -/
theorem exists_mixture_coupling_of_ae
    {T X Y : Type*} [MeasurableSpace T]
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : ProbabilityMeasure T) (K : Kernel T X) (J : Kernel T Y)
    [IsMarkovKernel K] [IsMarkovKernel J] {C : Set (X × Y)} (hC : IsClosed C)
    (d : T → ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    (hBudget : ∫⁻ t, d t ∂ρ.toMeasure ≤ ε)
    (hCouple : ∀ᵐ t ∂ρ.toMeasure, ∃ π : ProbabilityMeasure (X × Y),
      π.toMeasure.fst=K t ∧ π.toMeasure.snd=J t ∧ π.toMeasure Cᶜ ≤ d t) :
    ∃ π : ProbabilityMeasure (X × Y),
      π.toMeasure.fst=K ∘ₘ ρ.toMeasure ∧ π.toMeasure.snd=J ∘ₘ ρ.toMeasure ∧
        π.toMeasure Cᶜ ≤ ε := by
  let μ : ProbabilityMeasure X := ⟨K ∘ₘ ρ.toMeasure, inferInstance⟩
  let ν : ProbabilityMeasure Y := ⟨J ∘ₘ ρ.toMeasure, inferInstance⟩
  have hHall : ∀ U : Set X, MeasurableSet U → ∀ V : Set Y, MeasurableSet V →
      Disjoint (U ×ˢ V) C → μ.toMeasure.real U + ν.toMeasure.real V ≤ 1+ε.toReal := by
    intro U hU V hV hD
    have hPoint : ∀ᵐ t ∂ρ.toMeasure, K t U + J t V ≤ 1+d t := by
      filter_upwards [hCouple] with t ht
      obtain ⟨π,hL,hR,hDef⟩ := ht
      rw [← hL,← hR]
      exact rectangular_bound_of_relation_coupling hU hV hD hDef
    have hInt : μ.toMeasure U + ν.toMeasure V ≤ 1+ε := by
      change (K ∘ₘ ρ.toMeasure) U + (J ∘ₘ ρ.toMeasure) V ≤ 1+ε
      rw [Measure.bind_apply hU K.aemeasurable,Measure.bind_apply hV J.aemeasurable,
        ← lintegral_add_left (K.measurable_coe hU)]
      refine (lintegral_mono_ae hPoint).trans ?_
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add_right hBudget _
    have hOne : (1:ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hOne,hε⟩) hInt
    simpa only [ENNReal.toReal_add (measure_ne_top μ.toMeasure U) (measure_ne_top ν.toMeasure V),
      ENNReal.toReal_add hOne hε,ENNReal.toReal_one,measureReal_def] using h
  obtain ⟨π,hL,hR,hGood⟩ := exists_coupling_of_rectangular_Hall μ ν hC ENNReal.toReal_nonneg hHall
  refine ⟨π,hL,hR,?_⟩
  have hMass := measureReal_add_measureReal_compl (μ := π.toMeasure) hC.measurableSet
  have hOne : π.toMeasure.real univ = 1 := by simp [measureReal_def]
  rw [hOne] at hMass
  have hGoodReal : 1-ε.toReal ≤ π.toMeasure.real C := by
    have h := ENNReal.toReal_mono (measure_ne_top π.toMeasure C) hGood
    rw [ENNReal.toReal_ofReal'] at h
    exact (le_max_left _ _).trans h
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hε).mp
  change π.toMeasure.real Cᶜ ≤ ε.toReal
  linarith only [hMass,hGoodReal]

/-- A pointwise ordered coupling on a measurable event gives a mixture
coupling whose failure probability is at most the probability of its complement. -/
theorem exists_mixture_coupling_of_good_set
    {T X Y : Type*} [MeasurableSpace T]
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : ProbabilityMeasure T) (K : Kernel T X) (J : Kernel T Y)
    [IsMarkovKernel K] [IsMarkovKernel J] {C : Set (X × Y)} (hC : IsClosed C)
    {A : Set T} (hA : MeasurableSet A)
    (hCouple : ∀ᵐ t ∂ρ.toMeasure, t ∈ A → ∃ π : ProbabilityMeasure (X × Y),
      π.toMeasure.fst=K t ∧ π.toMeasure.snd=J t ∧ ∀ᵐ z ∂π.toMeasure, z ∈ C) :
    ∃ π : ProbabilityMeasure (X × Y),
      π.toMeasure.fst=K ∘ₘ ρ.toMeasure ∧ π.toMeasure.snd=J ∘ₘ ρ.toMeasure ∧
        π.toMeasure Cᶜ ≤ ρ.toMeasure Aᶜ := by
  let d := Aᶜ.indicator (fun _ : T => (1:ℝ≥0∞))
  have hI : (∫⁻ t,d t ∂ρ.toMeasure) ≤ ρ.toMeasure Aᶜ := by
    rw [lintegral_indicator_const hA.compl,one_mul]
  apply exists_mixture_coupling_of_ae ρ K J hC d (measure_ne_top _ _) hI
  filter_upwards [hCouple] with t ht
  by_cases h : t ∈ A
  · obtain ⟨π,hL,hR,hGood⟩ := ht h
    have hz : π.toMeasure Cᶜ = 0 := ae_iff.mp hGood
    exact ⟨π,hL,hR,hz.trans_le zero_le⟩
  · let π : ProbabilityMeasure (X × Y) := ⟨(K t).prod (J t),inferInstance⟩
    have hD : d t = 1 := indicator_of_mem h _
    refine ⟨π,Measure.fst_prod,Measure.snd_prod,?_⟩
    rw [hD,← measure_univ (μ := π.toMeasure)]
    exact measure_mono (subset_univ _)

end
end AggarwalHuang
