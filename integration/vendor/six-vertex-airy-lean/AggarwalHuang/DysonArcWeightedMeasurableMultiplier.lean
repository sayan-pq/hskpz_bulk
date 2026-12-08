import AggarwalHuang.DysonContourArcs

/-! # A bounded Borel factor preserves the genuine native absolute mass estimate -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.native_mass_mul_measurable_bound
    {a b M : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (H F : ℂ → ℂ) (hF : Measurable F)
    (hH : IntervalIntegrable (fun q => U.velocity q*H (U.path q)) volume a b)
    (hBound : ∀ q ∈ Ioo a b,‖F (U.path q)‖ ≤ M) :
    IntervalIntegrable (fun q => U.velocity q*(H (U.path q)*F (U.path q))) volume a b ∧
      (∫ q in a..b,‖U.velocity q*(H (U.path q)*F (U.path q))‖) ≤
        M*(∫ q in a..b,‖U.velocity q*H (U.path q)‖) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let K := fun q => U.velocity q*H (U.path q)
  let L := fun q => U.velocity q*(H (U.path q)*F (U.path q))
  have hKI : Integrable K μ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp hH
  have hFM : AEStronglyMeasurable (fun q => F (U.path q)) μ :=
    (hF.comp_aemeasurable (U.continuousOn_path.aestronglyMeasurable measurableSet_Icc).aemeasurable).aestronglyMeasurable
  have hNoA : ∀ᵐ q : ℝ ∂volume,q ≠ a := ae_iff.mpr (by simp)
  have hNoB : ∀ᵐ q : ℝ ∂volume,q ≠ b := ae_iff.mpr (by simp)
  have hB : ∀ᵐ q : ℝ ∂μ,‖F (U.path q)‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hNoA,ae_restrict_of_ae hNoB] with q hq hqa hqb
    exact hBound q ⟨lt_of_le_of_ne hq.1 hqa.symm,lt_of_le_of_ne hq.2 hqb⟩
  have hProd : Integrable (fun q => F (U.path q) * K q) μ := Integrable.bdd_mul hKI hFM hB
  have hLI : Integrable L μ := hProd.congr (ae_of_all _ fun q => by dsimp only [L,K];ring)
  have hDom : ∀ᵐ q : ℝ ∂μ,‖L q‖ ≤ M*‖K q‖ := by
    filter_upwards [hB] with q hq
    have hEq : L q=F (U.path q)*K q := by dsimp only [L,K];ring
    rw [hEq,norm_mul]
    exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  have hMass := integral_mono_ae hLI.norm (hKI.norm.const_mul M) hDom
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr hLI,?_⟩
  rw [integral_const_mul] at hMass
  simpa only [μ,L,K,intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc] using hMass

end
end AggarwalHuang
