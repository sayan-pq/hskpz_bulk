import AggarwalHuang.DysonBandSaddleSensitivity

/-! # Relative Hessian control at two genuine nearby saddles -/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem norm_nearby_dysonSaddleHessian_sub_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hNear : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/2) :
    ‖dysonSaddleHessian x u₂ v₂-dysonSaddleHessian x u₁ v₁‖ ≤
      9*‖dysonSaddleHessian x u₁ v₁‖/v₁*
        ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let F (E : ℝ) (w : ℂ) := (w-(E:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹
  obtain ⟨D,hD,hBound⟩ := hasDerivAt_dysonPhaseDeriv_near_saddle x ht hv₁ hMass₁ hNear
  change HasDerivAt (F a) D (stieltjesSpectralPoint u₂ v₂) at hD
  have hB := hasDerivAt_dysonPhaseDeriv_at_saddle x ht hv₂ hMass₂
  change HasDerivAt (F b) (dysonSaddleHessian x u₂ v₂) (stieltjesSpectralPoint u₂ v₂) at hB
  have hEqual : F a=(fun w => F b w+((b-a:ℝ):ℂ)/(t:ℂ)) := by
    funext w
    dsimp only [F]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have hB' : HasDerivAt (F a) (dysonSaddleHessian x u₂ v₂) (stieltjesSpectralPoint u₂ v₂) := by
    rw [hEqual]
    exact hB.add_const _
  rw [hD.unique hB'] at hBound
  exact hBound

theorem norm_nearby_dysonSaddleHessian_sub_le_one_eighth {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hClose : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/72) :
    ‖dysonSaddleHessian x u₂ v₂-dysonSaddleHessian x u₁ v₁‖ ≤
      ‖dysonSaddleHessian x u₁ v₁‖/8 := by
  have hNear : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/2 := by
    linarith only [hClose,hv₁]
  have h := norm_nearby_dysonSaddleHessian_sub_le x ht hv₁ hv₂ hMass₁ hMass₂ hNear
  refine h.trans ((mul_le_mul_of_nonneg_left hClose (by positivity)).trans_eq ?_)
  field_simp
  ring

end
end AggarwalHuang
