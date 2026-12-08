import AggarwalHuang.AffineIntervalProductIntegrabilityInverse
import AggarwalHuang.DysonAffineProductIntegrability

/-! # Physical native contour products inherit integrability from their affine parametrizations -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem orientedAffineDysonContourArcs_product_integrable_of_native
    (S T : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T))
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (hab₁ : a₁ ≠ b₁) (hcd₁ : c₁ < d₁)
    (hab₂ : a₂ ≠ b₂) (hcd₂ : c₂ < d₂) (F : ℂ → ℂ → ℂ)
    (hNative : Integrable (dysonNativeProductKernel
      (orientedAffineDysonContourArc S hS hSD a₁ b₁ c₁ d₁ hcd₁)
      (orientedAffineDysonContourArc T hT hTD a₂ b₂ c₂ d₂ hcd₂) F)
      ((volume.restrict (Ioc c₁ d₁)).prod (volume.restrict (Ioc c₂ d₂)))) :
    IntegrableOn (dysonNativeProductKernel (c1DysonContourArc S hS hSD a₁ b₁)
      (c1DysonContourArc T hT hTD a₂ b₂) F) (uIcc a₁ b₁ ×ˢ uIcc a₂ b₂) (volume.prod volume) := by
  have hIcc : IntegrableOn (dysonNativeProductKernel
      (orientedAffineDysonContourArc S hS hSD a₁ b₁ c₁ d₁ hcd₁)
      (orientedAffineDysonContourArc T hT hTD a₂ b₂ c₂ d₂ hcd₂) F)
      (Icc c₁ d₁ ×ˢ Icc c₂ d₂) (volume.prod volume) := by
    simpa only [IntegrableOn,restrict_Ioc_eq_restrict_Icc,Measure.prod_restrict] using hNative
  have hEq : (fun p : ℝ×ℝ => (((b₁-a₁)/(d₁-c₁)*(b₂-a₂)/(d₂-c₂):ℝ):ℂ)*
      dysonNativeProductKernel (c1DysonContourArc S hS hSD a₁ b₁) (c1DysonContourArc T hT hTD a₂ b₂) F
        (affineIntervalParameter a₁ b₁ c₁ d₁ p.1,affineIntervalParameter a₂ b₂ c₂ d₂ p.2))=
      dysonNativeProductKernel (orientedAffineDysonContourArc S hS hSD a₁ b₁ c₁ d₁ hcd₁)
        (orientedAffineDysonContourArc T hT hTD a₂ b₂ c₂ d₂ hcd₂) F := by
    funext p
    unfold dysonNativeProductKernel
    change _=((((b₁-a₁)/(d₁-c₁):ℝ):ℂ)*deriv S (affineIntervalParameter a₁ b₁ c₁ d₁ p.1))*
      ((((b₂-a₂)/(d₂-c₂):ℝ):ℂ)*deriv T (affineIntervalParameter a₂ b₂ c₂ d₂ p.2))*
      F (S (affineIntervalParameter a₁ b₁ c₁ d₁ p.1)) (T (affineIntervalParameter a₂ b₂ c₂ d₂ p.2))
    push_cast
    dsimp only [c1DysonContourArc]
    ring
  apply integrableOn_affineInterval_product_of_pullback hab₁ hcd₁ hab₂ hcd₂
    (dysonNativeProductKernel (c1DysonContourArc S hS hSD a₁ b₁) (c1DysonContourArc T hT hTD a₂ b₂) F)
  rwa [hEq]

end
end AggarwalHuang
