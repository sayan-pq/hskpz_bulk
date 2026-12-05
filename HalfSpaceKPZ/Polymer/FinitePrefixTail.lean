module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Including the finite prefix of an eventually uniform tail bound -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- For decreasing tail events with empty limit at each index, an
eventual uniform probability bound extends to all indices by increasing
the threshold. -/
theorem exists_uniform_measure_le_of_eventually_of_decreasing
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω) [∀ n, IsFiniteMeasure (μ n)]
    (E : ℕ → ℕ → Set Ω) (mE : ∀ n k, NullMeasurableSet (E n k) (μ n))
    (hAnti : ∀ n, Antitone (E n)) (hEmpty : ∀ n, ⋂ k, E n k = ∅)
    {ε : ℝ≥0∞} (hε : 0 < ε) (h : ∃ k, ∀ᶠ n in atTop, μ n (E n k) ≤ ε) :
    ∃ k, ∀ n, μ n (E n k) ≤ ε := by
  obtain ⟨k₀,h₀⟩ := h
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 h₀
  have hLim (n : ℕ) : Tendsto (fun k => μ n (E n k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ n) (mE n) (hAnti n)
      ⟨0,measure_ne_top _ _⟩
    simpa only [Function.comp_def,hEmpty n,measure_empty] using h
  have hSmall : ∀ᶠ k : ℕ in atTop, ∀ i : Fin n₀, μ i.val (E i.val k) ≤ ε := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((hLim i.val).eventually_lt_const hε).mono fun _ hk => hk.le
  obtain ⟨k,hk,hk₀⟩ := (hSmall.and (eventually_ge_atTop k₀)).exists
  refine ⟨k,?_⟩
  intro n
  by_cases hn : n₀ ≤ n
  · exact (measure_mono (hAnti n hk₀)).trans (hn₀ n hn)
  · exact hk ⟨n,lt_of_not_ge hn⟩

end HalfSpaceKPZ.Polymer
