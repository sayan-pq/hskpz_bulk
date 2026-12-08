import AggarwalHuang.DysonMixedCutoffRadiusComparison
import AggarwalHuang.ComplexNearbyMorseDirections
import AggarwalHuang.DysonGeneralSaddleDirections
import AggarwalHuang.DysonMorseSmallPhaseScale

/-! # Actual common Morse frames at the two intermediate-ascent cutoffs -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1600000

theorem exists_dyson_source_exponential_annulus_frame {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|) :
    let r := dysonResidueRadialCutoff x u₁ v₁ P
    let κ := ‖dysonSaddleHessian x u₁ v₁‖
    ∃ G₁ G₂ : OpenPartialHomeomorph ℂ ℂ,∃ d e : ℂ,
      (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁ ∧
      (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂ ∧
      G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) ∧
      G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400) ∧
      closedBall 0 (v₁/1600) ⊆ G₁.target ∧ closedBall 0 (v₂/1600) ⊆ G₂.target ∧
      ‖d‖=1 ∧ ‖e-d‖ ≤ (1/7:ℝ) ∧ ‖e‖ ≤ (8/7:ℝ) ∧
      dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ) ∧
      dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ) ∧
      0 < r ∧ 0 < κ ∧ κ*r^2/2=(P^2)⁻¹ ∧
      10*r ≤ v₁/6400 ∧ 10*r ≤ v₂/6400 ∧
      ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r/100 := by
  intro r κ
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hNear,-,-,-,hSmall,-⟩ := dyson_mixed_intrinsic_cutoff_radii_comparable
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  change ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r/100 at hNear
  change r ≤ v₁/10000 at hSmall
  have hHessian := norm_nearby_dysonSaddleHessian_sub_le_one_eighth x ht hv₁ hv₂ hMass₁ hMass₂
    (by linarith only [hNear,hSmall,hv₁])
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₁ : dysonSaddleHessian x u₁ v₁ ≠ 0 := norm_pos_iff.mp hκ
  have hH₂ : dysonSaddleHessian x u₂ v₂ ≠ 0 := norm_pos_iff.mp
    ((dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _))
  obtain ⟨G₁,hG₁,hSrc₁,hTarget₁,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₁ hMass₁
  obtain ⟨G₂,hG₂,hSrc₂,hTarget₂,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₂ hMass₂
  obtain ⟨d,-,hd,-,hD,-,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u₁ v₁)
  let e := d*halfLogRoot (dysonSaddleHessian x u₁ v₁/dysonSaddleHessian x u₂ v₂)
  obtain ⟨hE,hClose,he⟩ := nearby_quadratic_direction_properties hH₁ hH₂ hHessian hd hD
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < r at hr
  change κ*r^2/2=(P^2)⁻¹ at hScale
  have heL : (6/7:ℝ) ≤ ‖e‖ := by
    have h := norm_sub_norm_le d e
    rw [hd,norm_sub_rev] at h
    linarith only [h,hClose]
  have hInv10 : ((P/10)^2)⁻¹=100*(P^2)⁻¹ := by field_simp [hP0.ne'];ring
  have hScale₁ : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*(10*r)^2=((P/10)^2)⁻¹ := by
    rw [hD]
    simp only [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (dysonSaddleHessian x u₁ v₁)),Complex.norm_ofNat]
    change κ/2*(10*r)^2=((P/10)^2)⁻¹
    rw [hInv10]
    nlinarith only [hScale]
  have hScale₂ : ‖dysonSaddleHessian x u₂ v₂*e^2/2‖*(10*r)^2=((P/10)^2)⁻¹ := by
    rw [hE]
    simp only [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (dysonSaddleHessian x u₁ v₁)),Complex.norm_ofNat]
    change κ/2*(10*r)^2=((P/10)^2)⁻¹
    rw [hInv10]
    nlinarith only [hScale]
  have hRadius₁ := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₁ k₁
    (by linarith only [hP] : 100000 ≤ P/10) (by rw [hd];norm_num : (6/7:ℝ) ≤ ‖d‖)
    (hBand₁.trans (by norm_num)) hScale₁
  have hRadius₂ := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₂ k₂
    (by linarith only [hP] : 100000 ≤ P/10) heL (hBand₂.trans (by norm_num)) hScale₂
  exact ⟨G₁,G₂,d,e,hG₁,hG₂,hSrc₁,hSrc₂,hTarget₁,hTarget₂,hd,hClose,he,hD,hE,hr,hκ,hScale,
    by linarith only [hRadius₁,hv₁],by linarith only [hRadius₂,hv₂],hNear⟩

end
end AggarwalHuang
