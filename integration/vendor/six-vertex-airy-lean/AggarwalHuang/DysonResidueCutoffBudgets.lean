import AggarwalHuang.DysonResidueRadialCutoff
import AggarwalHuang.MorsePhaseCutoffCenterBudget
import AggarwalHuang.DysonNearbySaddleHessian
import AggarwalHuang.DysonSaddleCondition

/-! # Source data control both neighboring residue-core radii -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 800000

theorem phase_radius_budget_of_conditioning {P κ v r : ℝ}
    (hP : 1000000 ≤ P) (hκ : 0 < κ) (hv : 0 < v) (_hr : 0 ≤ r)
    (hScale : κ*r^2/2=(P^2)⁻¹) (hCondition : 1 ≤ 5*v^2*κ) :
    r ≤ v/10000 ∧ 8*r ≤ v/400 ∧ κ*(8*r)^2 ≤ 1/10 := by
  have hP0 : 0 < P := by linarith
  have hBudget : 2*(10000:ℝ)^2*(P^2)⁻¹ ≤ 1/5 := by
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP,sq_nonneg (P-1000000)]
  have hSq : (10000*r)^2 ≤ v^2 := by
    apply (mul_le_mul_iff_right₀ hκ).mp
    nlinarith only [hScale,hBudget,hCondition]
  have hSmall : r ≤ v/10000 := by nlinarith only [hSq,hv,_hr]
  have hBudget' : 128*(P^2)⁻¹ ≤ 1/10 := by
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP,sq_nonneg (P-1000000)]
  exact ⟨hSmall,by linarith only [hSmall,hv],by nlinarith only [hScale,hBudget']⟩

theorem phase_radii_comparison {κ κ₂ r s ε : ℝ} (_hκ : 0 < κ) (hκ₂ : 0 < κ₂)
    (hr : 0 ≤ r) (_hs : 0 ≤ s) (hCompare : κ ≤ 2*κ₂)
    (hR : κ*r^2/2=ε) (hS : κ₂*s^2/2=ε) : s ≤ 2*r := by
  have hMul := mul_le_mul_of_nonneg_right hCompare (sq_nonneg r)
  have hSq : s^2 ≤ 2*r^2 := by
    apply (mul_le_mul_iff_right₀ hκ₂).mp
    nlinarith only [hMul,hR,hS]
  nlinarith only [hSq,hr,_hs]

theorem dyson_nearby_residue_cutoff_budgets {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
    let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
    ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₁ ∧
      ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₂ ∧
      r₁ ≤ 2*r₂ ∧ r₂ ≤ 2*r₁ ∧ H₁ ≤ 2*H₂ ∧ H₂ ≤ 2*H₁ ∧
      8*r₁ ≤ v₁/400 ∧ 8*r₂ ≤ v₂/400 ∧
      H₁*(8*r₁)^2 ≤ 1/10 ∧ H₂*(8*r₂)^2 ≤ 1/10 := by
  intro r₁ r₂ H₁ H₂
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hH₁ : 0 < H₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < H₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change H₁*r₁^2/2=(P^2)⁻¹ at hScale₁
  change H₂*r₂^2/2=(P^2)⁻¹ at hScale₂
  have hCond₁ := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁
    (hBand₁.trans (by norm_num))
  have hCond₂ := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₂ k₂
    (hBand₂.trans (by norm_num))
  obtain ⟨hSmall₁,hRSmall₁,hBudget₁⟩ := phase_radius_budget_of_conditioning hP hH₁ hv₁ hr₁.le hScale₁ hCond₁
  obtain ⟨hSmall₂,hRSmall₂,hBudget₂⟩ := phase_radius_budget_of_conditioning hP hH₂ hv₂ hr₂.le hScale₂ hCond₂
  have hUpper₁ : H₁ ≤ 2*P := (norm_dysonSaddleHessian_le x ht hv₁ hMass₁).trans (by
    rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ) ≤ 2))
  have hUpper₂ : H₂ ≤ 2*P := (norm_dysonSaddleHessian_le x ht hv₂ hMass₂).trans (by
    rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ) ≤ 2))
  have hCenter₁ := norm_centers_le_morse_phase_radius_of_polynomial_window hP1 (le_refl P) hr₁.le
    hUpper₁ hScale₁ hShift hCenters
  have hCenter₂ := norm_centers_le_morse_phase_radius_of_polynomial_window hP1 (le_refl P) hr₂.le
    hUpper₂ hScale₂ hShift hCenters
  have hNear : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/72 := by
    linarith only [hCenter₁,hSmall₁,hv₁]
  have hDiff := norm_nearby_dysonSaddleHessian_sub_le_one_eighth x ht hv₁ hv₂ hMass₁ hMass₂ hNear
  have hTri₁ := norm_sub_norm_le (dysonSaddleHessian x u₁ v₁) (dysonSaddleHessian x u₂ v₂)
  have hTri₂ := norm_sub_norm_le (dysonSaddleHessian x u₂ v₂) (dysonSaddleHessian x u₁ v₁)
  rw [norm_sub_rev (dysonSaddleHessian x u₁ v₁) (dysonSaddleHessian x u₂ v₂)] at hTri₁
  have hCompare₁ : H₁ ≤ 2*H₂ := by change _ ≤ H₁/8 at hDiff;change H₁-H₂ ≤ _ at hTri₁;linarith only [hDiff,hTri₁,hH₁]
  have hCompare₂ : H₂ ≤ 2*H₁ := by change _ ≤ H₁/8 at hDiff;change H₂-H₁ ≤ _ at hTri₂;linarith only [hDiff,hTri₂,hH₁]
  exact ⟨hCenter₁,hCenter₂,
    phase_radii_comparison hH₂ hH₁ hr₂.le hr₁.le hCompare₂ hScale₂ hScale₁,
    phase_radii_comparison hH₁ hH₂ hr₁.le hr₂.le hCompare₁ hScale₁ hScale₂,
    hCompare₁,hCompare₂,hRSmall₁,hRSmall₂,hBudget₁,hBudget₂⟩

end
end AggarwalHuang
