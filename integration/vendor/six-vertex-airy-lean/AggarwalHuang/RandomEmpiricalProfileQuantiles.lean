import AggarwalHuang.MeasurableProfileQuantiles
import AggarwalHuang.RandomEmpiricalConvolutionProfile

/-!
# Measurable classical locations of the actual random-source profile
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- Classical locations of the explicit random-source density are
measurable for every fixed rank, including the extended endpoint ranks. -/
theorem measurable_randomEmpiricalProfile_classicalLocation
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → Fin (m+1) → ℝ) (hA : Measurable A)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    Measurable (fun ω => finiteClassicalLocation
      (volume.withDensity (fun z => ENNReal.ofReal (randomEmpiricalConvolutionProfile A hM hτ ω z))) n j) := by
  apply measurable_density_finiteClassicalLocation
    (randomEmpiricalConvolutionProfile A hM hτ)
    (measurable_randomEmpiricalConvolutionProfile A hA hM hτ)
    (integrable_randomEmpiricalConvolutionProfile A hM hτ)
    (randomEmpiricalConvolutionProfile_nonneg A hM hτ) hM
    (integral_randomEmpiricalConvolutionProfile A hM hτ) _ hn j
  intro ω
  have hCompact : IsCompact (tsupport (randomEmpiricalConvolutionProfile A hM hτ ω)) :=
    hasCompactSupport_randomEmpiricalConvolutionProfile A hM hτ ω
  obtain ⟨a,ha⟩ := hCompact.bddBelow
  obtain ⟨b,hb⟩ := hCompact.bddAbove
  refine ⟨a,b,?_⟩
  intro x hx
  by_contra hNonzero
  have hIn : x ∈ tsupport (randomEmpiricalConvolutionProfile A hM hτ ω) :=
    subset_closure hNonzero
  exact hx ⟨ha hIn,hb hIn⟩

/-- The same measurability statement for the actual mass-scaled
empirical semicircle convolution used in Proposition 11.2. -/
theorem measurable_randomSourceConvolution_classicalLocation
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → Fin (m+1) → ℝ) (hA : Measurable A)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    Measurable (fun ω => finiteClassicalLocation
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hM) hτ) n j) := by
  have h := measurable_randomEmpiricalProfile_classicalLocation A hA hM hτ hn j
  simpa only [randomEmpiricalConvolutionProfile_measure_eq] using h

end
end AggarwalHuang
