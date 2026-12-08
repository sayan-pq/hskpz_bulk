import AggarwalHuang.RandomEmpiricalConvolutionDensity

/-!
# Mass, source support and tails of the concrete random profile
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem real_mass_smul_dysonEmpiricalLaw {m : ℕ} (x : Fin (m+1) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    (M.toNNReal • (dysonEmpiricalLaw x : Measure ℝ)).real univ=M := by
  rw [measureReal_def,Measure.coe_nnreal_smul_apply,measure_univ,mul_one,
    ENNReal.coe_toReal,Real.coe_toNNReal M hM]

theorem ae_smul_dysonEmpiricalLaw_mem_of_all {m : ℕ} (x : Fin (m+1) → ℝ)
    (M : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hMem : ∀ i,x i ∈ S) :
    ∀ᵐ z ∂(M.toNNReal • (dysonEmpiricalLaw x : Measure ℝ)),z ∈ S := by
  apply Measure.ae_smul_measure
  change ∀ᵐ z ∂((Measure.uniformOfFinset Finset.univ).map x),z ∈ S
  exact (ae_map_iff (Measurable.of_discrete (f := x)).aemeasurable hS).mpr (ae_of_all _ hMem)

/-- The actual convolution tail is the integral of its explicit
random-source density, with the endpoint convention used in the profiles. -/
theorem randomSourceConvolution_tail_eq_profile_integral
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) (q : ℝ) :
    (semicircleFreeConvolutionMeasure
      (M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hM) hτ).real (Ici q)=
      ∫ z in Ici q,randomEmpiricalConvolutionProfile A hM hτ ω z := by
  rw [← randomEmpiricalConvolutionProfile_measure_eq A hM hτ ω,measureReal_def,
    withDensity_apply _ measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_randomEmpiricalConvolutionProfile A hM hτ ω).integrableOn
      (ae_of_all _ (randomEmpiricalConvolutionProfile_nonneg A hM hτ ω)),
    ENNReal.toReal_ofReal (integral_nonneg (randomEmpiricalConvolutionProfile_nonneg A hM hτ ω))]

end
end AggarwalHuang
