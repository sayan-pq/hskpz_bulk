import AggarwalHuang.CouplingResamplingImprovement

/-!
# Integrating conditional witnesses without a measurable choice

A countable family of measurable profile events supplies a measurable
subevent of the desired witness event. Resampling preserves each
exterior condition, and invariance integrates the conditional bound.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Countably many fixed witnesses permit a measurable good subevent
even when the target event is stated by an unrestricted existential. -/
theorem measure_failure_of_countable_conditional_witnesses
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : Kernel X X)
    (hInv : K ∘ₘ μ=μ) {E F : Set X} (hE : MeasurableSet E)
    (A B : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hCover : E ⊆ ⋃ i, A i) (hWitness : ∀ i, A i ∩ B i ⊆ F)
    (hExterior : ∀ x ∈ E, ∀ i, x ∈ A i → K x (A i)ᶜ=0)
    (hOutside : ∀ x ∉ E, K x E=0)
    (δ : X → ℝ≥0∞)
    (hBound : ∀ x ∈ E, ∀ i, x ∈ A i → K x (B i)ᶜ ≤ δ x) :
    ∃ G : Set X, MeasurableSet G ∧ G ⊆ F ∧
      μ (E \ G) ≤ ∫⁻ x in E, δ x ∂μ ∧ μ (E \ F) ≤ ∫⁻ x in E, δ x ∂μ := by
  let G := ⋃ i, A i ∩ B i
  have hG : MeasurableSet G := MeasurableSet.iUnion fun i => (hA i).inter (hB i)
  have hGF : G ⊆ F := iUnion_subset hWitness
  have hPoint (x : X) : K x (E \ G) ≤ E.indicator δ x := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
      have hAi : ∀ᵐ y ∂K x, y ∈ A i := by
        rw [ae_iff]
        exact hExterior x hx i hi
      refine (measure_mono_ae ?_).trans (hBound x hx i hi)
      filter_upwards [hAi] with y hy
      intro hBad hBi
      exact hBad.2 (mem_iUnion.mpr ⟨i,hy,hBi⟩)
    · rw [indicator_of_notMem hx]
      exact (measure_mono diff_subset).trans_eq (hOutside x hx)
  have hFail : μ (E \ G) ≤ ∫⁻ x in E, δ x ∂μ := by
    rw [← invariantKernel_event_integral μ K hInv (hE.diff hG),← lintegral_indicator hE]
    exact lintegral_mono hPoint
  exact ⟨G,hG,hGF,hFail,(measure_mono (diff_subset_diff_right hGF)).trans hFail⟩

end
end AggarwalHuang
