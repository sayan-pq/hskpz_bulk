import SixVertexJams.TightProbabilityLaws
import SixVertexJams.WeakSequenceTightness
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak limits of couplings with closed support constraints
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams
open scoped ENNReal Topology

noncomputable section

theorem tight_coupling_sequence_of_projections {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {μs : ℕ → ProbabilityMeasure (X × Y)}
    (hX : IsTightMeasureSet (range fun j => (μs j : Measure (X × Y)).map Prod.fst))
    (hY : IsTightMeasureSet (range fun j => (μs j : Measure (X × Y)).map Prod.snd)) :
    IsTightMeasureSet (range fun j => (μs j : Measure (X × Y))) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK, hXK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hX _ hε₂
  obtain ⟨L, hL, hYL⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hY _ hε₂
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hh : (K ×ˢ L)ᶜ = Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
    ext z
    change ¬(z.1 ∈ K ∧ z.2 ∈ L) ↔ z.1 ∉ K ∨ z.2 ∉ L
    tauto
  rw [hh]
  calc
    _ ≤ (μs j : Measure (X × Y)) (Prod.fst ⁻¹' Kᶜ) +
        (μs j : Measure (X × Y)) (Prod.snd ⁻¹' Lᶜ) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := by
      rw [← Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl,
        ← Measure.map_apply measurable_snd hL.isClosed.measurableSet.compl]
      exact add_le_add (hXK _ (mem_range_self j)) (hYL _ (mem_range_self j))
    _ = ε := ENNReal.add_halves ε

/-- Marginal weak convergence and eventually satisfied closed constraints pass
to a coupling of the limiting laws. -/
theorem exists_coupling_of_weak_marginals {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (κ : ℕ → ProbabilityMeasure (X × Y))
    (hLeft : Tendsto (fun j => (κ j).map Prod.fst) atTop (𝓝 μ))
    (hRight : Tendsto (fun j => (κ j).map Prod.snd) atTop (𝓝 ν))
    {ι : Type*} (C : ι → Set (X × Y))
    (hC : ∀ i, IsClosed (C i))
    (hOrder : ∀ i, ∀ᶠ j in atTop, ∀ᵐ z ∂(κ j : Measure (X × Y)), z ∈ C i) :
    ∃ ρ : ProbabilityMeasure (X × Y),
      ρ.map Prod.fst = μ ∧
      ρ.map Prod.snd = ν ∧
      ∀ i, ∀ᵐ z ∂(ρ : Measure (X × Y)), z ∈ C i := by
  have hL : IsTightMeasureSet (range fun j => (κ j : Measure (X × Y)).map Prod.fst) := by
    have ht := isTightMeasureSet_of_weak (X := X)
      (μs := fun j => (κ j).map Prod.fst) hLeft
    simpa only [ProbabilityMeasure.toMeasure_map] using ht
  have hR : IsTightMeasureSet (range fun j => (κ j : Measure (X × Y)).map Prod.snd) := by
    have ht := isTightMeasureSet_of_weak (X := Y)
      (μs := fun j => (κ j).map Prod.snd) hRight
    simpa only [ProbabilityMeasure.toMeasure_map] using ht
  have hκ := tight_coupling_sequence_of_projections (μs := κ) hL hR
  obtain ⟨ρ, ψ, hψ, hρ⟩ := exists_weakSubsequence_of_tight κ hκ
  have hLeft' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (κ ∘ ψ) ρ hρ continuous_fst
  have hRight' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (κ ∘ ψ) ρ hρ continuous_snd
  refine ⟨ρ, tendsto_nhds_unique hLeft' (hLeft.comp hψ.tendsto_atTop),
    tendsto_nhds_unique hRight' (hRight.comp hψ.tendsto_atTop), ?_⟩
  intro i
  have hEv : ∀ᶠ j in atTop, ((κ ∘ ψ) j : Measure (X × Y)) (C i)ᶜ = 0 := by
    filter_upwards [hψ.tendsto_atTop.eventually (hOrder i)] with j hj
    exact ae_iff.mp hj
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ (hC i).isOpen_compl
  rw [liminf_congr hEv, liminf_const] at h
  exact ae_iff.mpr (nonpos_iff_eq_zero.mp h)

end
end AggarwalHuang
