import AggarwalHuang.ConditionalCountableWitness
import Mathlib.Topology.Compactness.Lindelof

/-!
# Integrating fixed profile witnesses from exterior neighborhoods

Second countability supplies a countable subcover of the exterior
parameter space. This converts locally valid fixed profiles into the
measurable witness event used by resampling, without choosing profiles
measurably as a function of the exterior.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Open exterior neighborhoods suffice for integrating conditional
fixed-profile estimates in a second-countable parameter space. -/
theorem measure_failure_of_open_conditional_witnesses
    {X Y W : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (K : Kernel X X) (hInv : K ∘ₘ μ=μ)
    {E F : Set X} (hE : MeasurableSet E)
    (param : X → Y) (hParam : Measurable param)
    (U : W → Set Y) (hU : ∀ w,IsOpen (U w))
    (B : W → Set X) (hB : ∀ w,MeasurableSet (B w))
    (hCover : ∀ x ∈ E,∃ w,param x ∈ U w)
    (hWitness : ∀ w,(param ⁻¹' U w) ∩ B w ⊆ F)
    (hExterior : ∀ x ∈ E,∀ᵐ y ∂K x,param y=param x)
    (hOutside : ∀ x ∉ E,K x E=0)
    (δ : X → ℝ≥0∞)
    (hBound : ∀ x ∈ E,∀ w,param x ∈ U w → K x (B w)ᶜ ≤ δ x) :
    ∃ G : Set X,MeasurableSet G ∧ G ⊆ F ∧
      μ (E \ G) ≤ ∫⁻ x in E,δ x ∂μ ∧ μ (E \ F) ≤ ∫⁻ x in E,δ x ∂μ := by
  classical
  by_cases hNonempty : E.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hNonempty
    obtain ⟨w₀,hw₀⟩ := hCover x₀ hx₀
    haveI : Nonempty W := ⟨w₀⟩
    have hCoverParam : param '' E ⊆ ⋃ w,U w := by
      rintro y ⟨x,hx,rfl⟩
      exact mem_iUnion.mpr (hCover x hx)
    obtain ⟨f,hf⟩ := (HereditarilyLindelof_LindelofSets (param '' E)).indexed_countable_subcover
      U hU hCoverParam
    let A := fun i : ℕ => param ⁻¹' U (f i)
    have hA (i : ℕ) : MeasurableSet (A i) := (hU (f i)).measurableSet.preimage hParam
    have hCountableCover : E ⊆ ⋃ i,A i := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hf ⟨x,hx,rfl⟩)
      exact mem_iUnion.mpr ⟨i,hi⟩
    have hPreserve (x : X) (hx : x ∈ E) (i : ℕ) (hi : x ∈ A i) : K x (A i)ᶜ=0 := by
      apply ae_iff.mp
      exact (hExterior x hx).mono fun y hy => by
        change param y ∈ U (f i)
        rw [hy]
        exact hi
    exact measure_failure_of_countable_conditional_witnesses μ K hInv hE A
      (fun i => B (f i)) hA (fun i => hB (f i)) hCountableCover
      (fun i => hWitness (f i)) hPreserve hOutside δ
      (fun x hx i hi => hBound x hx (f i) hi)
  · have hEmpty : E=∅ := Set.not_nonempty_iff_eq_empty.mp hNonempty
    refine ⟨∅,MeasurableSet.empty,empty_subset F,?_,?_⟩ <;> simp only [hEmpty,empty_diff,
      measure_empty,Measure.restrict_empty,lintegral_zero_measure,le_refl]

end
end AggarwalHuang
