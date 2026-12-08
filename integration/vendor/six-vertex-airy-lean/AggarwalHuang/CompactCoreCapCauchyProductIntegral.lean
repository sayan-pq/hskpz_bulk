import AggarwalHuang.DysonFarLeftSecondCapNativeIntegral

/-! # Compact-core cap integration from actual Gaussian Cauchy products -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 4500000

theorem compact_core_cap_cauchy_product_integrable_integral_norm_le {n : ℕ}
    (x : Fin n → ℝ) (t a b E : ℝ) (GA GB : VerticalGraph) (S : ℝ → ℂ)
    (J : Set ℝ) (hJ : MeasurableSet J) (f : Bool) {h C U RA RB M : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hRA : 0 ≤ RA) (hRB : 0 ≤ RB)
    (hIA : Integrable (dysonGraphColoredGaussianSinglePoleNativeProduct x t a E GA S false f)
      ((volume : Measure ℝ).prod (volume.restrict J)))
    (hIB : Integrable (dysonGraphColoredGaussianSinglePoleNativeProduct x t b E GB S false f)
      ((volume : Measure ℝ).prod (volume.restrict J)))
    (hDenNe : ∀ r ∈ J,gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f (S r)) ≠ 0)
    (hDenM : ∀ r ∈ J,‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f (S r))‖ ≤ M)
    (K : ℝ×ℝ → ℂ)
    (hKM : AEStronglyMeasurable (fun p : ℝ×ℝ => dysonConjugateIf f (deriv S p.2)*K p)
      ((volume.restrict (Icc 0 h)).prod (volume.restrict J)))
    (hKP : ∀ᵐ p : ℝ×ℝ ∂(volume.restrict (Icc 0 h)).prod (volume.restrict J),
      ‖K p‖ ≤ C*(U*‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f (S p.2)))⁻¹‖*
        (gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a (dysonConjugateIf f (S p.2))+
          gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b (dysonConjugateIf f (S p.2)))+
        RA*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a (dysonConjugateIf f (S p.2))+
        RB*gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b (dysonConjugateIf f (S p.2)))) :
    let μ := (volume.restrict (Icc 0 h)).prod (volume.restrict J)
    let F := fun p : ℝ×ℝ => dysonConjugateIf f (deriv S p.2)*K p
    Integrable F μ ∧ (∫ p,‖F p‖ ∂μ) ≤
      h*C*((U+RA*M)*(∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a E GA S false f p‖
          ∂(volume : Measure ℝ).prod (volume.restrict J))+
        (U+RB*M)*(∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t b E GB S false f p‖
          ∂(volume : Measure ℝ).prod (volume.restrict J))) := by
  intro μ F
  let ν := (volume : Measure ℝ).restrict J
  let η := (volume : Measure ℝ).restrict (Icc 0 h)
  let gA := fun r => ∫ y,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a E GA S false f (y,r)‖
  let gB := fun r => ∫ y,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t b E GB S false f (y,r)‖
  have hGA : Integrable gA ν := hIA.integral_norm_prod_right
  have hGB : Integrable gB ν := hIB.integral_norm_prod_right
  have hMajI : Integrable (fun p : ℝ×ℝ => C*((U+RA*M)*gA p.2+(U+RB*M)*gB p.2)) μ :=
    (((hGA.const_mul (U+RA*M)).add (hGB.const_mul (U+RB*M))).comp_snd η).const_mul C
  have hAEJ : ∀ᵐ p : ℝ×ℝ ∂μ,p.2 ∈ J :=
    (Measure.ae_prod_iff_ae_ae (hJ.preimage measurable_snd)).2 (ae_of_all _ fun _ => ae_restrict_mem hJ)
  have hDom : ∀ᵐ p : ℝ×ℝ ∂μ,‖F p‖ ≤ C*((U+RA*M)*gA p.2+(U+RB*M)*gB p.2) := by
    filter_upwards [hAEJ,hKP] with p hp hK
    let z := dysonConjugateIf f (S p.2)
    let den := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z
    have hDen : den ≠ 0 := hDenNe p.2 hp
    have hNormDen : ‖den‖ ≠ 0 := norm_ne_zero_iff.mpr hDen
    have hRaw (G : VerticalGraph) (c : ℝ) :
        ‖deriv S p.2‖*gaussianGraphSinglePoleAbsoluteMass G (dysonStartingPolynomial x) t c z=
          ‖den‖*(∫ y,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t c E G S false f (y,p.2)‖) := by
      rw [integral_norm_dysonGraphColoredGaussianSinglePoleNativeProduct]
      change _=‖den‖*(‖deriv S p.2‖*‖den⁻¹‖*gaussianGraphSinglePoleAbsoluteMass G (dysonStartingPolynomial x) t c z)
      rw [norm_inv]
      field_simp
    have hRawA : ‖deriv S p.2‖*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z ≤ M*gA p.2 := by
      rw [hRaw]
      exact mul_le_mul_of_nonneg_right (hDenM p.2 hp) (integral_nonneg (fun _ => norm_nonneg _))
    have hRawB : ‖deriv S p.2‖*gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z ≤ M*gB p.2 := by
      rw [hRaw]
      exact mul_le_mul_of_nonneg_right (hDenM p.2 hp) (integral_nonneg (fun _ => norm_nonneg _))
    have hMain := mul_le_mul_of_nonneg_left hK (norm_nonneg (deriv S p.2))
    have hRAA := mul_le_mul_of_nonneg_left hRawA hRA
    have hRBB := mul_le_mul_of_nonneg_left hRawB hRB
    have hA := mul_le_mul_of_nonneg_left (add_le_add hRAA hRBB) hC
    have hNormGA : gA p.2=‖deriv S p.2‖*‖den⁻¹‖*
        gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z :=
      integral_norm_dysonGraphColoredGaussianSinglePoleNativeProduct x t a E GA S f p.2
    have hNormGB : gB p.2=‖deriv S p.2‖*‖den⁻¹‖*
        gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z :=
      integral_norm_dysonGraphColoredGaussianSinglePoleNativeProduct x t b E GB S f p.2
    dsimp only [F]
    rw [norm_mul,norm_dysonConjugateIf]
    rw [hNormGA,hNormGB] at hA ⊢
    dsimp only [den,z] at *
    nlinarith only [hMain,hA]
  have hFI : Integrable F μ := hMajI.mono' hKM hDom
  refine ⟨hFI,(integral_mono_ae hFI.norm hMajI hDom).trans_eq ?_⟩
  rw [integral_prod _ hMajI]
  simp only [integral_const_mul]
  rw [integral_add (hGA.const_mul (U+RA*M)) (hGB.const_mul (U+RB*M))]
  simp only [integral_const_mul]
  rw [←integral_prod_symm _ hIA.norm,←integral_prod_symm _ hIB.norm]
  have hVol : (volume.restrict (Icc (0:ℝ) h)).real univ=h := by
    simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hh]
  simp only [integral_const,smul_eq_mul,hVol]
  ring

end
end AggarwalHuang
