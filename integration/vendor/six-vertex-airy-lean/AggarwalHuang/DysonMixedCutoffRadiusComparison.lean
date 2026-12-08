import AggarwalHuang.DysonNearbySaddleHessian
import AggarwalHuang.DysonResidueCutoffBudgets
import AggarwalHuang.DysonResidueRadialCutoff
import AggarwalHuang.MorsePhaseCutoffCenterBudget

/-! # Nearby actual saddles have comparable intrinsic phase-cutoff radii -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 2600000

private theorem hundred_window_le_inverse_square {P : ℝ} (hP : 1 ≤ P) :
    100*(8*P*(10000*P^10)⁻¹) ≤ (P^2)⁻¹ := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPow : P^3 ≤ P^10 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP : (1:ℝ)≤P^7) (pow_nonneg hP0.le 3)
    convert h using 1 <;> ring
  have hTyped : (800*P)/(10000*P^10) ≤ (1:ℝ)/P^2 :=
    (div_le_div_iff₀ (by positivity : 0 < 10000*P^10) (sq_pos_of_pos hP0)).mpr
      (by nlinarith only [hPow,pow_nonneg hP0.le 10])
  convert hTyped using 1 <;> simp only [div_eq_mul_inv] <;> ring

private theorem radii_comparable_of_scales {κ₁ κ₂ r₁ r₂ ε : ℝ}
    (hκ₁ : 0 < κ₁) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hScale₁ : κ₁*r₁^2/2=ε) (hScale₂ : κ₂*r₂^2/2=ε)
    (hClose : |κ₂-κ₁| ≤ κ₁/8) :
    r₁ ≤ (4/3:ℝ)*r₂ ∧ r₂ ≤ (4/3:ℝ)*r₁ := by
  have hBounds := abs_le.mp hClose
  have hLo : (7/8:ℝ)*κ₁ ≤ κ₂ := by linarith only [hBounds.1]
  have hHi : κ₂ ≤ (9/8:ℝ)*κ₁ := by linarith only [hBounds.2]
  have hS : κ₁*r₁^2=κ₂*r₂^2 := by linarith only [hScale₁,hScale₂]
  have hOne := mul_le_mul_of_nonneg_right hHi (sq_nonneg r₂)
  have hTwo := mul_le_mul_of_nonneg_right hLo (sq_nonneg r₂)
  have hSqOne : r₁^2 ≤ (9/8:ℝ)*r₂^2 := by
    apply (mul_le_mul_iff_right₀ hκ₁).mp
    nlinarith only [hS,hOne]
  have hSqTwo : r₂^2 ≤ (8/7:ℝ)*r₁^2 := by
    apply (mul_le_mul_iff_right₀ hκ₁).mp
    nlinarith only [hS,hTwo]
  constructor
  · apply (sq_le_sq₀ hr₁ (by positivity : 0 ≤ (4/3:ℝ)*r₂)).mp
    nlinarith only [hSqOne,sq_nonneg r₂]
  · apply (sq_le_sq₀ hr₂ (by positivity : 0 ≤ (4/3:ℝ)*r₁)).mp
    nlinarith only [hSqTwo,sq_nonneg r₁]

theorem dyson_mixed_intrinsic_cutoff_radii_comparable {m : ℕ}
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
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₁/100 ∧
    ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₂/100 ∧
    r₁ ≤ (4/3:ℝ)*r₂ ∧ r₂ ≤ (4/3:ℝ)*r₁ ∧ r₁ ≤ v₁/10000 ∧ r₂ ≤ v₂/10000 := by
  intro r₁ r₂
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change ‖dysonSaddleHessian x u₁ v₁‖*r₁^2/2=(P^2)⁻¹ at hScale₁
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hScale₂
  have hκ₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hκ₂ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hUpper₁ : ‖dysonSaddleHessian x u₁ v₁‖ ≤ 2*P := by
    exact (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by rw [div_eq_mul_inv];linarith only [hInv])
  have hUpper₂ : ‖dysonSaddleHessian x u₂ v₂‖ ≤ 2*P := by
    exact (norm_dysonSaddleHessian_le x ht hv₂ hMass₂).trans (by rw [div_eq_mul_inv];linarith only [hInv])
  have hε₁ := inverse_square_le_morse_phase_radius hP1 hr₁.le hUpper₁ hScale₁
  have hε₂ := inverse_square_le_morse_phase_radius hP1 hr₂.le hUpper₂ hScale₂
  have hWindow := mul_le_mul_of_nonneg_left hShift (show 0 ≤ 8*P by positivity)
  have hHundred := hundred_window_le_inverse_square hP1
  have hNear₁ : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₁/100 := by
    nlinarith only [hCenters,hWindow,hHundred,hε₁]
  have hNear₂ : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₂/100 := by
    nlinarith only [hCenters,hWindow,hHundred,hε₂]
  have hSmall₁ := (phase_radius_budget_of_conditioning hP hκ₁ hv₁ hr₁.le hScale₁
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁
      (hBand₁.trans (by norm_num : (1/4:ℝ)≤1/2)))).1
  have hSmall₂ := (phase_radius_budget_of_conditioning hP hκ₂ hv₂ hr₂.le hScale₂
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₂ k₂
      (hBand₂.trans (by norm_num : (1/4:ℝ)≤1/2)))).1
  have hHess := norm_nearby_dysonSaddleHessian_sub_le_one_eighth x ht hv₁ hv₂ hMass₁ hMass₂
    (by linarith only [hNear₁,hSmall₁,hv₁])
  have hNorm := (abs_norm_sub_norm_le _ _).trans hHess
  obtain ⟨hR₁,hR₂⟩ := radii_comparable_of_scales hκ₁ hr₁.le hr₂.le hScale₁ hScale₂ hNorm
  exact ⟨hNear₁,hNear₂,hR₁,hR₂,by linarith only [hSmall₁,hv₁],by linarith only [hSmall₂,hv₂]⟩

end
end AggarwalHuang
