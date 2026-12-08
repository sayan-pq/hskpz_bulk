import AggarwalHuang.ConvolutionProfileFromQuantileBounds
import AggarwalHuang.RandomEmpiricalProfileProperties

/-!
# The actual random profile bounds from its source and classical locations

The support, density and tail requirements in Corollary 11.3 follow
from the source bounds and the classical-location envelope in the first
part of Proposition 11.2. They introduce no additional profile estimate.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- A single constant works for every concrete random source satisfying
the source interval and the classical-location envelope on its good event. -/
theorem exists_randomSourceProfile_bounds_of_classical_upper_bounds
    {B P : ℝ} (hB : 1 ≤ B) (hP : 1 ≤ P) :
    ∃ U : ℝ,2 ≤ U ∧ P ≤ U ∧
      ∀ {Ω : Type*} {m n k : ℕ},0 < n → 0 < k →
      ∀ (A : Ω → Fin (m+1) → ℝ) {M τ L : ℝ} (hM : 0 < M) (hτ : 0 < τ),
        1 ≤ L → B⁻¹ ≤ τ → τ ≤ B → M=(n:ℝ)/(k:ℝ) → M=L^(3/2:ℝ) →
      ∀ G : Set Ω,
      (∀ ω ∈ G,∀ i,A ω i ∈ Icc (-4*B*L) 0) →
      ∀ m₀ : ℕ,((m₀:ℝ)+2)/(k:ℝ) ≤ 1 →
      let ν (ω : Ω) := semicircleFreeConvolutionMeasure
        (M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hM) hτ
      (∀ ω ∈ G,∀ j < n,m₀ ≤ j →
        upperTailQuantile (fun s => (ν ω).real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)) ≤
          P-P⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) →
      ∀ ω ∈ G,
        let ρ := randomEmpiricalConvolutionProfile A hM hτ ω
        Integrable ρ volume ∧ (∀ x,0 ≤ ρ x ∧ ρ x ≤ U*(max 1 (-x))^(3/4:ℝ)) ∧
        (∀ x ∉ Icc (-U*L) (U*L^(3/4:ℝ)),ρ x=0) ∧
        (∀ x : ℝ,x ≤ -1 → (∫ z in Ici x,ρ z) ≤ U*|x|^(3/2:ℝ)) ∧
        (∫ z in Ici U,ρ z) ≤ ((m₀:ℝ)+1/2)/(k:ℝ) := by
  obtain ⟨U,hU,hPU,hBounds⟩ := exists_convolutionProfile_bounds_of_classical_upper_bounds hB hP
  refine ⟨U,hU,hPU,?_⟩
  intro Ω m n k hn hk A M τ L hM hτ hL hτLower hτUpper hMass hMassL G hSource m₀ hRankCost ν hUpper ω hω ρ
  let μ := M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ)
  have hμ : μ ≠ 0 := smul_dysonEmpiricalLaw_ne_zero (A ω) hM
  have hμMass : μ.real univ=(n:ℝ)/(k:ℝ) := (real_mass_smul_dysonEmpiricalLaw (A ω) hM.le).trans hMass
  have hμMassL : μ.real univ=L^(3/2:ℝ) := (real_mass_smul_dysonEmpiricalLaw (A ω) hM.le).trans hMassL
  have hSourceAE : ∀ᵐ x ∂μ,x ∈ Icc (-4*B*L) 0 :=
    ae_smul_dysonEmpiricalLaw_mem_of_all (A ω) M measurableSet_Icc (hSource ω hω)
  have h := hBounds μ hμ hL hτ hτLower hτUpper hn hk hμMass hμMassL hSourceAE m₀ hRankCost (hUpper ω hω)
  refine ⟨integrable_randomEmpiricalConvolutionProfile A hM hτ ω,?_,?_,?_,?_⟩
  · intro x
    simpa only [ρ,randomEmpiricalConvolutionProfile_eq_density] using h.2.1 x
  · intro x hx
    simpa only [ρ,randomEmpiricalConvolutionProfile_eq_density] using h.2.2.1 x hx
  · intro x hx
    rw [← randomSourceConvolution_tail_eq_profile_integral A hM hτ ω x]
    exact h.2.2.2.1 x hx
  · rw [← randomSourceConvolution_tail_eq_profile_integral A hM hτ ω U]
    exact h.2.2.2.2

end
end AggarwalHuang
