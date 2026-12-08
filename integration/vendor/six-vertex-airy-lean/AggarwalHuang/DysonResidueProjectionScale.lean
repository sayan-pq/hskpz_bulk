import AggarwalHuang.DysonResidueCutoffBudgets

/-! # A common source-determined box fits both mixed Morse projections -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 600000

theorem phase_radius_le_height_div_large_cap {P κ v r : ℝ} (hP : 1000000 ≤ P)
    (hκ : 0 < κ) (hv : 0 < v) (hScale : κ*r^2/2=(P^2)⁻¹)
    (hCondition : 1 ≤ 5*v^2*κ) : r ≤ v/100000 := by
  have hP0 : 0 < P := by linarith
  have hBudget : 2*(100000:ℝ)^2*(P^2)⁻¹ ≤ 1/5 := by
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP,sq_nonneg (P-1000000)]
  have hSq : (100000*r)^2 ≤ v^2 := by
    apply (mul_le_mul_iff_right₀ hκ).mp
    nlinarith only [hScale,hBudget,hCondition]
  nlinarith only [hSq,hv]

theorem dyson_residue_common_projection_scale {m : ℕ} (x : Fin (m+1) → ℝ)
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
    let ρ := 2*max r₁ r₂
    0 < ρ ∧ ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ ∧
      ρ ≤ v₁/6400 ∧ ρ ≤ v₂/6400 ∧ ρ ≤ 4*r₁ ∧ ρ ≤ 4*r₂ := by
  intro r₁ r₂ ρ
  have hP0 : 0 < P := by linarith
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  have hH₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ :=
    (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hSmall₁ := phase_radius_le_height_div_large_cap hP hH₁ hv₁ hScale₁
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁ (hBand₁.trans (by norm_num)))
  have hSmall₂ := phase_radius_le_height_div_large_cap hP hH₂ hv₂ hScale₂
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₂ k₂ (hBand₂.trans (by norm_num)))
  obtain ⟨hCenter,-,h12,h21,-,-,-,-,-,-⟩ := dyson_nearby_residue_cutoff_budgets x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  have hMax₁ : max r₁ r₂ ≤ 2*r₁ := max_le (by linarith only [hr₁]) h21
  have hMax₂ : max r₁ r₂ ≤ 2*r₂ := max_le h12 (by linarith only [hr₂])
  have hMaxPos : 0 < max r₁ r₂ := hr₁.trans_le (le_max_left _ _)
  have hRho₁ : ρ ≤ 4*r₁ := by dsimp only [ρ];linarith only [hMax₁]
  have hRho₂ : ρ ≤ 4*r₂ := by dsimp only [ρ];linarith only [hMax₂]
  refine ⟨by dsimp only [ρ];positivity,?_,?_,?_,hRho₁,hRho₂⟩
  · exact hCenter.trans ((le_max_left r₁ r₂).trans (by dsimp only [ρ];linarith only [hMaxPos]))
  · nlinarith only [hRho₁,hSmall₁,hv₁]
  · nlinarith only [hRho₂,hSmall₂,hv₂]

end
end AggarwalHuang
