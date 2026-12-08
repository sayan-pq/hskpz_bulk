import AggarwalHuang.DysonMorseGraphResidueAnalyticIntegral

/-! # Actual Gaussian, height and velocity data for the local analytic residue triple -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1400000

theorem dysonMorse_graph_residue_local_point_data {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hBudget₁ : ‖dysonSaddleHessian x u₁ v₁‖*(4*ρ)^2 ≤ 1/10)
    (hBudget₂ : ‖dysonSaddleHessian x u₂ v₂‖*(4*ρ)^2 ≤ 1/10)
    (p : ℝ × (ℝ × ℝ)) (hp : p ∈ Icc (-ρ) ρ ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)) :
    let W := dysonMorseRay G₁ d
    let Z₁ := dysonMorseRay G₂ (I*e)
    let Z₂ := dysonMorseRay G₁ (I*d)
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    (ρ ≤ (W p.1).im ∧ ρ ≤ (Z₁ p.2.1).im ∧ ρ ≤ (Z₂ p.2.2).im) ∧
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (W p.1)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (Z₂ p.2.2)‖ ≤ 3 ∧
    ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b (Z₁ p.2.1) (Z₂ p.2.2)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (Z₁ p.2.1)‖ ≤ 24*‖dysonSaddleHessian x u₂ v₂‖*ρ ∧
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (Z₂ p.2.2)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (Z₁ p.2.1)‖ ≤ 3 ∧
    ‖deriv W p.1*deriv Z₁ p.2.1*deriv Z₂ p.2.2‖ ≤ 27 := by
  intro W Z₁ Z₂ a b
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hd
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hd hρ₁ (abs_le.mpr hp.1)
  have hZ₁ := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ (abs_le.mpr hp.2.1)
  have hZ₂ := norm_dysonMorseRay_sub_center_le x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁ (abs_le.mpr hp.2.2)
  change ‖W p.1-stieltjesSpectralPoint u₁ v₁‖ ≤ (16/7:ℝ)*ρ at hW
  change ‖Z₁ p.2.1-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*ρ at hZ₁
  change ‖Z₂ p.2.2-stieltjesSpectralPoint u₁ v₁‖ ≤ (16/7:ℝ)*ρ at hZ₂
  have hCross := norm_sub_le_norm_sub_add_norm_sub (Z₂ p.2.2) (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
  rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)] at hCross
  have hBig₁ : 4*ρ ≤ v₁/400 := by linarith only [hρ₁,hv₁]
  have hBig₂ : 4*ρ ≤ v₂/400 := by linarith only [hρ₂,hv₂]
  have hWBig : ‖W p.1-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*ρ := by linarith only [hW,hρ]
  have hZ₂Big : ‖Z₂ p.2.2-stieltjesSpectralPoint u₁ v₁‖ ≤ 4*ρ := by linarith only [hZ₂,hρ]
  have hZ₁Big : ‖Z₁ p.2.1-stieltjesSpectralPoint u₂ v₂‖ ≤ 4*ρ := by linarith only [hZ₁,hρ]
  have hZ₂Cross : ‖Z₂ p.2.2-stieltjesSpectralPoint u₂ v₂‖ ≤ 4*ρ := by linarith only [hCross,hZ₂,hCenters,hρ]
  have hGA := dyson_local_gaussian_ratio_norm_le_three x ht hv₁ hMass₁ hBig₁ hBudget₁ hWBig hZ₂Big
  have hGB := dyson_local_gaussian_ratio_norm_le_three x ht hv₂ hMass₂ hBig₂ hBudget₂ hZ₂Cross hZ₁Big
  have hDD := norm_dslope_gaussianInverseHeat_div_le_local_linear x ht hv₂ hMass₂
    (by positivity : 0 ≤ 4*ρ) hBig₂ hBudget₂ hZ₂Cross hZ₁Big
  change ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b (Z₂ p.2.2) (Z₁ p.2.1)/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (Z₁ p.2.1)‖ ≤ _ at hDD
  rw [gaussianAnalyticDividedDifference_symm] at hDD
  have hHeight (z : ℂ) (u v : ℝ) (hNorm : ‖z-stieltjesSpectralPoint u v‖ ≤ (16/7:ℝ)*ρ)
      (hR : ρ ≤ v/6400) : ρ ≤ z.im := by
    have h := (Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)).trans hNorm
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at h
    linarith only [(abs_le.mp h).1,hR,hρ]
  refine ⟨⟨hHeight _ _ _ hW hρ₁,hHeight _ _ _ hZ₁ hρ₂,hHeight _ _ _ hZ₂ hρ₁⟩,hGA,
    hDD.trans_eq (by ring),hGB,?_⟩
  obtain ⟨D₁,hD₁,hD₁B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hd hρ₁ (abs_le.mpr hp.1)
  obtain ⟨D₂,hD₂,hD₂B⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ (abs_le.mpr hp.2.1)
  obtain ⟨D₃,hD₃,hD₃B⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁ (abs_le.mpr hp.2.2)
  rw [hD₁.deriv,hD₂.deriv,hD₃.deriv,norm_mul,norm_mul]
  have h12 := mul_le_mul hD₁B hD₂B (norm_nonneg D₂) (by norm_num : (0:ℝ) ≤ 3)
  have h123 := mul_le_mul h12 hD₃B (norm_nonneg D₃) (by norm_num : (0:ℝ) ≤ 3*3)
  norm_num at h123
  exact h123

end
end AggarwalHuang
