import SixVertexJams.BrownianContinuous
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- Ordered real random variables with the same law agree almost surely. -/
theorem ae_eq_of_ordered_same_real_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hLaw : μ.map u = μ.map v) (hOrder : u ≤ᵐ[μ] v) :
    u =ᵐ[μ] v := by
  classical
  have hRat (q : ℚ) : ∀ᵐ ω ∂μ, u ω < (q : ℝ) ↔ v ω < (q : ℝ) := by
    let A := u ⁻¹' Iio (q : ℝ)
    let B := v ⁻¹' Iio (q : ℝ)
    have hA : MeasurableSet A := hu measurableSet_Iio
    have hB : MeasurableSet B := hv measurableSet_Iio
    have hμ : μ A = μ B := by
      change μ (u ⁻¹' Iio (q : ℝ)) = μ (v ⁻¹' Iio (q : ℝ))
      rw [← Measure.map_apply hu measurableSet_Iio, ← Measure.map_apply hv measurableSet_Iio, hLaw]
    let f := B.indicator (fun _ : Ω => (1 : ℝ≥0∞))
    let g := A.indicator (fun _ : Ω => (1 : ℝ≥0∞))
    have hOrder' : f ≤ᵐ[μ] g := by
      filter_upwards [hOrder] with ω hω
      by_cases h : v ω < (q : ℝ)
      · have hB' : ω ∈ B := h
        have hA' : ω ∈ A := hω.trans_lt h
        change B.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ≤ A.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω
        rw [Set.indicator_of_mem hB', Set.indicator_of_mem hA']
      · have hB' : ω ∉ B := h
        change B.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ≤ A.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω
        rw [Set.indicator_of_notMem hB']
        exact bot_le
    have hf : (∫⁻ ω, f ω ∂μ) = μ B := lintegral_indicator_one hB
    have hg : (∫⁻ ω, g ω ∂μ) = μ A := lintegral_indicator_one hA
    have hEq : f =ᵐ[μ] g := ae_eq_of_ae_le_of_lintegral_le hOrder'
      (by rw [hf]; exact measure_ne_top _ _) ((measurable_const.indicator hA).aemeasurable)
      (by rw [hf, hg, hμ])
    filter_upwards [hEq, hOrder] with ω hω ho
    refine ⟨fun h => ?_, fun h => ho.trans_lt h⟩
    by_contra! h'
    have hB' : ω ∉ B := not_lt.mpr h'
    have hA' : ω ∈ A := h
    change B.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω = A.indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω at hω
    rw [Set.indicator_of_notMem hB', Set.indicator_of_mem hA'] at hω
    exact zero_ne_one hω
  have hBoth : ∀ᵐ ω ∂μ, ∀ q : ℚ, u ω < (q : ℝ) ↔ v ω < (q : ℝ) := ae_all_iff.mpr hRat
  filter_upwards [hBoth, hOrder] with ω hω ho
  apply le_antisymm ho
  by_contra! h
  obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn h
  exact (not_lt_of_ge hq₁.le) ((hω q).mp hq₀)

/-- In an ordered joint path limit, equality of the marginal laws forces a
zero gap in the supremum norm. This is the coupling step of Lemma 6.3. -/
theorem ae_eq_of_ordered_same_path_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : ℕ}
    {U V : Ω → Fin (m + 1) → Brownian.UnitPath}
    (hU : Measurable U) (hV : Measurable V) (hLaw : μ.map U = μ.map V)
    (hOrder : ∀ᵐ ω ∂μ, ∀ (j : Fin (m + 1)) (t : Brownian.UnitTime), U ω j t ≤ V ω j t) :
    U =ᵐ[μ] V := by
  haveI : Nonempty Brownian.UnitTime := ⟨Brownian.unitTimeZero⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq Brownian.UnitTime
  have hEval (j : Fin (m + 1)) (n : ℕ) : ∀ᵐ ω ∂μ, U ω j (s n) = V ω j (s n) := by
    let f (P : Fin (m + 1) → Brownian.UnitPath) : ℝ := P j (s n)
    have hF : Measurable f :=
      (continuous_eval_const (x := s n)).measurable.comp (measurable_pi_apply j)
    have hSame : μ.map (f ∘ U) = μ.map (f ∘ V) := by
      rw [← Measure.map_map hF hU, ← Measure.map_map hF hV, hLaw]
    exact ae_eq_of_ordered_same_real_law (hF.comp hU) (hF.comp hV) hSame
      (hOrder.mono fun ω hω => hω j (s n))
  have hBoth : ∀ᵐ ω ∂μ, ∀ j n, U ω j (s n) = V ω j (s n) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hEval j)
  filter_upwards [hBoth] with ω hω
  funext j
  apply ContinuousMap.ext
  intro t
  have hh : Set.range s ⊆ {t | U ω j t = V ω j t} := by
    rintro _ ⟨n, rfl⟩
    exact hω j n
  have hh' := closure_minimal hh (isClosed_eq (U ω j).continuous (V ω j).continuous)
  rw [hs.closure_range] at hh'
  exact hh' (mem_univ t)

end

end SixVertexJams
