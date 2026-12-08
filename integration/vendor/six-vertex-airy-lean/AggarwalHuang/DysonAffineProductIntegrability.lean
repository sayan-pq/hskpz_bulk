import AggarwalHuang.AffineIntervalProductIntegrability
import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # Exact oriented affine native products preserve genuine joint integrability -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem orientedAffineDysonContourArc_integral_any (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (a b c d : ℝ) (hcd : c < d) (f : ℂ → ℂ) :
    (orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd).integral f=
      (c1DysonContourArc S hDiff hDeriv a b).integral f := by
  let k := (b-a)/(d-c)
  let j := a-k*c
  let G := fun q => deriv S q*f (S q)
  have hQ (r : ℝ) : affineIntervalParameter a b c d r=k*r+j := by
    dsimp only [k,j,affineIntervalParameter]
    ring
  have hA : k*c+j=a := by dsimp only [j];ring
  have hB : k*d+j=b := by
    have h := affineIntervalParameter_right a b c d hcd.ne
    rw [hQ] at h
    exact h
  have hKernel : (fun r =>
      (orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd).velocity r*
        f ((orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd).path r))=
      (fun r => k • G (k*r+j)) := by
    funext r
    change (((b-a)/(d-c):ℝ):ℂ)*deriv S (affineIntervalParameter a b c d r)*f (S (affineIntervalParameter a b c d r))=_
    rw [hQ]
    simp only [Complex.real_smul,G,k]
    ring
  unfold DysonContourArc.integral
  rw [hKernel,intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_add,hA,hB]
  rfl

theorem orientedAffineDysonContourArcs_double_integral_any
    (S T : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T))
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) (hcd₁ : c₁ < d₁) (hcd₂ : c₂ < d₂) (F : ℂ → ℂ → ℂ) :
    (orientedAffineDysonContourArc S hS hSD a₁ b₁ c₁ d₁ hcd₁).integral (fun z =>
      (orientedAffineDysonContourArc T hT hTD a₂ b₂ c₂ d₂ hcd₂).integral (F z))=
    (c1DysonContourArc S hS hSD a₁ b₁).integral (fun z => (c1DysonContourArc T hT hTD a₂ b₂).integral (F z)) := by
  simp only [orientedAffineDysonContourArc_integral_any]

theorem orientedAffineDysonContourArcs_product_integrable
    (S T : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T))
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (hab₁ : a₁ ≠ b₁) (hcd₁ : c₁ < d₁)
    (hab₂ : a₂ ≠ b₂) (hcd₂ : c₂ < d₂) (F : ℂ → ℂ → ℂ)
    (hF : IntegrableOn (dysonNativeProductKernel (c1DysonContourArc S hS hSD a₁ b₁)
      (c1DysonContourArc T hT hTD a₂ b₂) F) (uIcc a₁ b₁ ×ˢ uIcc a₂ b₂) (volume.prod volume)) :
    Integrable (dysonNativeProductKernel
      (orientedAffineDysonContourArc S hS hSD a₁ b₁ c₁ d₁ hcd₁)
      (orientedAffineDysonContourArc T hT hTD a₂ b₂ c₂ d₂ hcd₂) F)
      ((volume.restrict (Ioc c₁ d₁)).prod (volume.restrict (Ioc c₂ d₂))) := by
  have h := integrableOn_affineInterval_product_pullback hab₁ hcd₁ hab₂ hcd₂
    (dysonNativeProductKernel (c1DysonContourArc S hS hSD a₁ b₁) (c1DysonContourArc T hT hTD a₂ b₂) F) hF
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
  rw [hEq] at h
  have hIoc := h.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [IntegrableOn,Measure.prod_restrict] using hIoc

end
end AggarwalHuang
