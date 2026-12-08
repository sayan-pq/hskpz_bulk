import AggarwalHuang.DysonNormalizedResidueExpansion
import AggarwalHuang.DysonResidueCoreDividedDifference
import AggarwalHuang.DysonSmallPhaseRadialVelocity
import AggarwalHuang.RectangleUniformKernelIntegral

/-! # The analytic--analytic residue core has a genuine uniform integral bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem measurable_dysonNormalizedResidueAnalyticProduct {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b : ℝ) :
    Measurable (fun z : ℂ × ℂ => dysonNormalizedResidueAnalyticProduct x GA GB t a b z.1 z.2) := by
  have hA := measurable_gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t a
  have hB := measurable_gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b
  have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hCA := measurable_verticalGraphCutValue GA
  have hCB := measurable_verticalGraphCutValue GB
  exact (((hA.div (hFa.comp measurable_snd)).mul (hB.div (hFb.comp measurable_fst))).mul
    (hCA.comp measurable_fst)).mul ((hCB.comp measurable_fst).sub measurable_const)

theorem dyson_residue_analytic_core_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P a b : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hColor : (a=dysonGraphEdge t x u₁ v₁ ∧ b=dysonGraphEdge t x u₂ v₂) ∨
      (a=dysonGraphEdge t x u₂ v₂ ∧ b=dysonGraphEdge t x u₁ v₁))
    (GA GB : VerticalGraph) (S₁ S₂ : ℝ → ℂ)
    (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hDeriv₁ : Continuous (deriv S₁)) (hDeriv₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let T := Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂
    let K := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
      dysonNormalizedResidueAnalyticProduct x GA GB t a b (S₁ r.1) (S₂ r.2)
    IntegrableOn K T ((volume : Measure ℝ).prod volume) ∧
      (∫ r in T,‖K r‖ ∂((volume : Measure ℝ).prod volume)) ≤ 147456*((P^2)⁻¹)^2 := by
  intro r₁ r₂ T K
  have hP0 : 0 < P := by linarith
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change ‖dysonSaddleHessian x u₁ v₁‖*r₁^2/2=(P^2)⁻¹ at hScale₁
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hScale₂
  let M : ℝ := 4*(48*‖dysonSaddleHessian x u₁ v₁‖*r₁)*(48*‖dysonSaddleHessian x u₂ v₂‖*r₂)
  have hZ₁ : Measurable (fun r : ℝ × ℝ => S₁ r.1) := hDiff₁.continuous.measurable.comp measurable_fst
  have hZ₂ : Measurable (fun r : ℝ × ℝ => S₂ r.2) := hDiff₂.continuous.measurable.comp measurable_snd
  have hPair : Measurable (fun r : ℝ × ℝ => (S₁ r.1,S₂ r.2)) := hZ₁.prodMk hZ₂
  have hBase : Measurable (fun z : ℂ × ℂ => dysonNormalizedResidueAnalyticProduct x GA GB t a b z.1 z.2) :=
    measurable_dysonNormalizedResidueAnalyticProduct x GA GB t a b
  have hRaw : Measurable (fun r : ℝ × ℝ => dysonNormalizedResidueAnalyticProduct x GA GB t a b (S₁ r.1) (S₂ r.2)) := by
    change Measurable ((fun z : ℂ × ℂ => dysonNormalizedResidueAnalyticProduct x GA GB t a b z.1 z.2) ∘
      (fun r : ℝ × ℝ => (S₁ r.1,S₂ r.2)))
    exact hBase.comp hPair
  have hV₁ : Measurable (fun r : ℝ × ℝ => deriv S₁ r.1) := hDeriv₁.measurable.comp measurable_fst
  have hV₂ : Measurable (fun r : ℝ × ℝ => deriv S₂ r.2) := hDeriv₂.measurable.comp measurable_snd
  have hK : Measurable K := (hV₁.mul hV₂).mul hRaw
  have hBound (r : ℝ × ℝ) (hr : r ∈ T) : ‖K r‖ ≤ M := by
    have hSq₁ : r.1^2 ≤ r₁^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg r.1) hr₁.le).mpr (abs_le.mpr hr.1)
    have hSq₂ : r.2^2 ≤ r₂^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg r.2) hr₂.le).mpr (abs_le.mpr hr.2)
    have hCore₁ : ‖dysonSaddleHessian x u₁ v₁‖*r.1^2/2 ≤ (P^2)⁻¹ :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq₁ (norm_nonneg _)) (by norm_num)).trans_eq hScale₁
    have hCore₂ : ‖dysonSaddleHessian x u₂ v₂‖*r.2^2/2 ≤ (P^2)⁻¹ :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq₂ (norm_nonneg _)) (by norm_num)).trans_eq hScale₂
    have hDD := dyson_residue_core_normalized_divided_differences x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hInv hShift hCenters (by positivity) hCore₁ (by positivity) hCore₂
      (hUpper₁ r.1) (hUpper₂ r.2) (hPhase₁ r.1) (hPhase₂ r.2)
    have hProduct : ‖dysonNormalizedResidueAnalyticProduct x GA GB t a b (S₁ r.1) (S₂ r.2)‖ ≤
        (48*‖dysonSaddleHessian x u₁ v₁‖*r₁)*(48*‖dysonSaddleHessian x u₂ v₂‖*r₂) := by
      rcases hColor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact norm_dysonNormalizedResidueAnalyticProduct_le x GA GB t _ _ _ _ hDD.1 hDD.2.2.1
      · exact (norm_dysonNormalizedResidueAnalyticProduct_le x GA GB t _ _ _ _ hDD.2.2.2 hDD.2.1).trans_eq (by ring)
    have hVOne := norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP S₁ hDiff₁ hDeriv₁ hUpper₁ hPhase₁ hCore₁
    have hVTwo := norm_deriv_dyson_small_radial_ascent_le_two x ht hv₂ hMass₂ k₂ hBand₂ hP S₂ hDiff₂ hDeriv₂ hUpper₂ hPhase₂ hCore₂
    have hVel : ‖deriv S₁ r.1‖*‖deriv S₂ r.2‖ ≤ 4 := by
      have h := mul_le_mul hVOne hVTwo (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      norm_num only at h
      exact h
    dsimp only [K,M]
    rw [norm_mul,norm_mul]
    have h := mul_le_mul hVel hProduct (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    exact h.trans_eq (by ring)
  obtain ⟨hI,hIntegral⟩ := rectangle_integrableOn_integral_norm_le hr₁.le hr₂.le
    (by dsimp only [M];positivity : 0 ≤ M) hK.aestronglyMeasurable hBound
  refine ⟨hI,hIntegral.trans_eq ?_⟩
  calc
    4*M*r₁*r₂ = 36864*(‖dysonSaddleHessian x u₁ v₁‖*r₁^2)*(‖dysonSaddleHessian x u₂ v₂‖*r₂^2) := by dsimp only [M];ring
    _ = _ := by
      rw [show ‖dysonSaddleHessian x u₁ v₁‖*r₁^2=2*(P^2)⁻¹ by linarith only [hScale₁],
        show ‖dysonSaddleHessian x u₂ v₂‖*r₂^2=2*(P^2)⁻¹ by linarith only [hScale₂]]
      ring

end
end AggarwalHuang
