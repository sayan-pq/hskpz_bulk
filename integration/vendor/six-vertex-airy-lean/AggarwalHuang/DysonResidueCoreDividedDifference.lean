import AggarwalHuang.DysonResidueCutoffBudgets
import AggarwalHuang.DysonResidueJumpDecomposition
import AggarwalHuang.DysonLocalGaussianDividedDifference
import AggarwalHuang.DysonSmallPhasePointLocalization

/-! # Actual neighboring core points satisfy all normalized analytic DD bounds -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 800000

theorem gaussianAnalyticDividedDifference_symm (p : Polynomial ℂ) (t E : ℝ) (w z : ℂ) :
    gaussianAnalyticDividedDifference p t E w z=gaussianAnalyticDividedDifference p t E z w := by
  by_cases h : w=z
  · rw [h]
  rw [gaussianAnalyticDividedDifference_of_ne p t E h,
    gaussianAnalyticDividedDifference_of_ne p t E (Ne.symm h)]
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h)]
  ring

theorem norm_small_ascent_sub_saddle_le_twice_residue_cutoff {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P q : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hq : 0 ≤ q) (hqP : q ≤ (P^2)⁻¹)
    {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)) :
    ‖z-stieltjesSpectralPoint u v‖ ≤ 2*dysonResidueRadialCutoff x u v P := by
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le (σ := 1) x ht hv hMass k hBand hP
    (Or.inl rfl) hq hqP hz (by simpa only [Complex.ofReal_one,mul_one] using hPhase)
  have hBall : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := by
    apply Metric.mem_ball.mpr;rw [dist_eq_norm];linarith only [hSmall,hv]
  have hLarge : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/100) := by
    apply Metric.mem_ball.mpr;rw [dist_eq_norm];linarith only [hSmall,hv]
  have hNF := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 z hLarge
  change finiteDysonPhase t (dysonGraphEdge t x u v) x z-
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)=
      dysonSaddleHessian x u v*(dysonSaddleMorseCoordinate x t u v z)^2/2 at hNF
  rw [hPhase,add_sub_cancel_left] at hNF
  have hNorm := congrArg norm hNF
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,norm_div,norm_mul,norm_pow,
    Complex.norm_ofNat] at hNorm
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv (by linarith : 0 < P)
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hSq : ‖dysonSaddleMorseCoordinate x t u v z‖^2 ≤ (dysonResidueRadialCutoff x u v P)^2 := by
    apply (mul_le_mul_iff_right₀ hH).mp
    nlinarith only [hNorm,hScale,hqP]
  have hC : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ dysonResidueRadialCutoff x u v P := by
    nlinarith only [hSq,hr,norm_nonneg (dysonSaddleMorseCoordinate x t u v z)]
  have hs : stieltjesSpectralPoint u v ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) :=
    Metric.mem_ball_self (by positivity)
  have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hBall).2
  have hZero := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  change dysonSaddleMorseCoordinate x t u v (stieltjesSpectralPoint u v)=0 at hZero
  rw [hZero,sub_zero] at hInv
  exact hInv.trans (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 2))

set_option maxHeartbeats 1700000 in
theorem dyson_residue_core_normalized_divided_differences {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ P q₁ q₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hq₁ : 0 ≤ q₁) (hqP₁ : q₁ ≤ (P^2)⁻¹) (hq₂ : 0 ≤ q₂) (hqP₂ : q₂ ≤ (P^2)⁻¹)
    {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (hPhase₁ : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₁=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q₁:ℂ))
    (hPhase₂ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z₂=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q₂:ℂ)) :
    let p := dysonStartingPolynomial x
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    ‖gaussianAnalyticDividedDifference p t a z₁ z₂/gaussianInverseHeatIntegrand p t a z₂‖ ≤
        48*‖dysonSaddleHessian x u₁ v₁‖*r₁ ∧
    ‖gaussianAnalyticDividedDifference p t a z₁ z₂/gaussianInverseHeatIntegrand p t a z₁‖ ≤
        48*‖dysonSaddleHessian x u₁ v₁‖*r₁ ∧
    ‖gaussianAnalyticDividedDifference p t b z₁ z₂/gaussianInverseHeatIntegrand p t b z₁‖ ≤
        48*‖dysonSaddleHessian x u₂ v₂‖*r₂ ∧
    ‖gaussianAnalyticDividedDifference p t b z₁ z₂/gaussianInverseHeatIntegrand p t b z₂‖ ≤
        48*‖dysonSaddleHessian x u₂ v₂‖*r₂ := by
  intro p a b r₁ r₂
  obtain ⟨hC₁,hC₂,hr₁₂,hr₂₁,-,-,hR₁,hR₂,hB₁,hB₂⟩ :=
    dyson_nearby_residue_cutoff_budgets x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hOwn₁ := norm_small_ascent_sub_saddle_le_twice_residue_cutoff x ht hv₁ hMass₁ k₁ hBand₁ hP hq₁ hqP₁ hz₁ hPhase₁
  have hOwn₂ := norm_small_ascent_sub_saddle_le_twice_residue_cutoff x ht hv₂ hMass₂ k₂ hBand₂ hP hq₂ hqP₂ hz₂ hPhase₂
  have hCross₁ : ‖z₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*r₁ := by
    have hTri := norm_sub_le_norm_sub_add_norm_sub z₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
    nlinarith only [hTri,hOwn₂,hC₁,hr₂₁,hr₁]
  have hCross₂ : ‖z₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 8*r₂ := by
    have hTri := norm_sub_le_norm_sub_add_norm_sub z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)] at hTri
    nlinarith only [hTri,hOwn₁,hC₂,hr₁₂,hr₂]
  have hOwn₁' : ‖z₁-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*r₁ := by linarith only [hOwn₁,hr₁]
  have hOwn₂' : ‖z₂-stieltjesSpectralPoint u₂ v₂‖ ≤ 8*r₂ := by linarith only [hOwn₂,hr₂]
  have hA₂ := norm_dslope_gaussianInverseHeat_div_le_local_linear x ht hv₁ hMass₁
    (by positivity : 0 ≤ 8*r₁) hR₁ hB₁ hOwn₁' hCross₁
  have hA₁ := norm_dslope_gaussianInverseHeat_div_le_local_linear x ht hv₁ hMass₁
    (by positivity : 0 ≤ 8*r₁) hR₁ hB₁ hCross₁ hOwn₁'
  have hB₁' := norm_dslope_gaussianInverseHeat_div_le_local_linear x ht hv₂ hMass₂
    (by positivity : 0 ≤ 8*r₂) hR₂ hB₂ hOwn₂' hCross₂
  have hB₂' := norm_dslope_gaussianInverseHeat_div_le_local_linear x ht hv₂ hMass₂
    (by positivity : 0 ≤ 8*r₂) hR₂ hB₂ hCross₂ hOwn₂'
  change ‖gaussianAnalyticDividedDifference p t a z₂ z₁/gaussianInverseHeatIntegrand p t a z₁‖ ≤ _ at hA₁
  change ‖gaussianAnalyticDividedDifference p t b z₂ z₁/gaussianInverseHeatIntegrand p t b z₁‖ ≤ _ at hB₁'
  rw [gaussianAnalyticDividedDifference_symm p t a z₂ z₁] at hA₁
  rw [gaussianAnalyticDividedDifference_symm p t b z₂ z₁] at hB₁'
  exact ⟨hA₂.trans_eq (by ring), hA₁.trans_eq (by ring),
    hB₁'.trans_eq (by ring), hB₂'.trans_eq (by ring)⟩

end
end AggarwalHuang
