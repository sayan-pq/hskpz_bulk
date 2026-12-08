import AggarwalHuang.DysonMorseNativeCoordinate
import AggarwalHuang.DysonMorseCoreScaleRange

/-! # The mixed real Morse projection has a definite positive derivative -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem re_mixed_near_identity_quotient_bounds {d e A B : ℂ}
    (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hA : ‖A-1‖ ≤ (1/8:ℝ)) (hB : ‖B-1‖ ≤ (1/8:ℝ)) (hInv : ‖B⁻¹‖ ≤ 2) :
    (1/4:ℝ) ≤ (e*B⁻¹*A/d).re ∧ (e*B⁻¹*A/d).re ≤ 2 := by
  have hdNe : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
  have hBNe : B ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,norm_one] at hB
    norm_num at hB
  have hAB : ‖A-B‖ ≤ (1/4:ℝ) := by
    have h := norm_sub_le (A-1) (B-1)
    rw [show (A-1)-(B-1)=A-B by ring] at h
    linarith only [h,hA,hB]
  have hRatio : ‖e/d-1‖ ≤ (1/7:ℝ) := by
    rw [div_sub_one hdNe,norm_div,hd,div_one]
    exact hNear
  have hEq : e*B⁻¹*A/d-e/d=e*(A-B)*B⁻¹/d := by
    field_simp [hdNe,hBNe]
  have hErr : ‖e*B⁻¹*A/d-e/d‖ ≤ (4/7:ℝ) := by
    rw [hEq,norm_div,norm_mul,norm_mul,hd,div_one]
    have hFirst := mul_le_mul he hAB (norm_nonneg (A-B)) (by norm_num : (0:ℝ) ≤ 8/7)
    have hSecond := mul_le_mul hFirst hInv (norm_nonneg B⁻¹) (by norm_num : (0:ℝ) ≤ (8/7)*(1/4))
    norm_num at hSecond ⊢
    exact hSecond
  have hRe₁ := (Complex.abs_re_le_norm (e/d-1)).trans hRatio
  have hRe₂ := (Complex.abs_re_le_norm (e*B⁻¹*A/d-e/d)).trans hErr
  simp only [Complex.sub_re,Complex.one_re] at hRe₁ hRe₂
  constructor <;> linarith only [(abs_le.mp hRe₁).1,(abs_le.mp hRe₁).2,
    (abs_le.mp hRe₂).1,(abs_le.mp hRe₂).2]

def dysonMixedMorseRealProjection {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) (q : ℝ) : ℝ :=
  (dysonSaddleMorseCoordinate x t u v (dysonMorseRay G e q)/d).re

theorem dysonMixedMorseRealProjection_deriv_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hq : |q| ≤ ρ) :
    let X := dysonMixedMorseRealProjection x t u₁ v₁ G₂ d e
    DifferentiableAt ℝ X q ∧ (1/4:ℝ) ≤ deriv X q ∧ deriv X q ≤ 2 := by
  intro X
  let w := dysonMorseRay G₂ e q
  let C₁ := dysonSaddleMorseCoordinate x t u₁ v₁
  let C₂ := dysonSaddleMorseCoordinate x t u₂ v₂
  obtain ⟨hArg,hW₂,-⟩ := dysonMorseRay_point_data x hv₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ hq
  have hDisplace := norm_dysonMorseRay_sub_center_le x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ hq
  have hTri := norm_sub_le_norm_sub_add_norm_sub w (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
  have hW₁ : w ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    change ‖w-stieltjesSpectralPoint u₂ v₂‖ ≤ (16/7:ℝ)*ρ at hDisplace
    linarith only [hTri,hDisplace,hCenters,hρ₁,hv₁]
  have hLarge : w ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/100) := Metric.mem_ball.mpr (by
    have h := Metric.mem_ball.mp hW₁
    linarith only [h,hv₁])
  have hC₁ : HasDerivAt C₁ (deriv C₁ w) w :=
    ((dysonSaddleMorseCoordinate_properties x ht hv₁ hMass₁).1.differentiableAt
      (Metric.isOpen_ball.mem_nhds hLarge)).hasDerivAt
  have hRay := hasDerivAt_dysonMorseRay_on_target x ht hv₂ hMass₂ hG₂ hSrc₂ e hArg
  rw [dysonMorseRay_deriv_eq x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ hq] at hRay
  have hX : HasDerivAt X ((e*(deriv C₂ w)⁻¹*deriv C₁ w/d).re) q := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt q ((hC₁.scomp q hRay).div_const d)
    unfold X dysonMixedMorseRealProjection
    simpa only [Function.comp_def,Complex.reCLM_apply,smul_eq_mul] using h
  have hBounds := re_mixed_near_identity_quotient_bounds hd hNear he
    (norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv₁ hMass₁ hW₁)
    (norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv₂ hMass₂ hW₂)
    (dysonSaddleMorse_inverse_derivative_bound x ht hv₂ hMass₂ hG₂ hSrc₂ hArg).2
  rw [hX.deriv]
  exact ⟨hX.differentiableAt,hBounds.1,hBounds.2⟩

end
end AggarwalHuang
