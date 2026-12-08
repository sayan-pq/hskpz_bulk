import AggarwalHuang.PhysicalVerticalCapNorm

/-! # True physical cap products inherit their actual canonical product integrability -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem physical_first_cap_product_integrable
    (H : ℂ → ℂ → ℂ) (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (U h l u : ℝ) (hh : 0 ≤ h) (hlu : l ≤ u) (e f reverse : Bool) :
    let C := physicalVerticalCap U h e reverse
    let V := if f then (c1DysonContourArc S hD hDC l u).conjugate else c1DysonContourArc S hD hDC l u
    let F := fun p : ℝ × ℝ => dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2)*
      H (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I)) (dysonConjugateIf f (S p.2))
    Integrable F ((volume.restrict (Icc 0 h)).prod (volume.restrict (Icc l u))) →
    IntegrableOn (dysonNativeProductKernel C.2.2 V H)
      (uIcc C.1 C.2.1 ×ˢ uIcc l u) (volume.prod volume) := by
  intro C V F hI
  have hEq : dysonNativeProductKernel C.2.2 V H=F := by
    funext p
    cases reverse <;> cases e <;> cases f <;> rfl
  have hMeasure : (volume.restrict (uIcc C.1 C.2.1)).prod (volume.restrict (uIcc l u))=
      (volume.restrict (Icc 0 h)).prod (volume.restrict (Icc l u)) := by
    rw [physical_vertical_cap_unoriented_interval U h e reverse hh,uIcc_of_le hlu]
  have hNative : Integrable (dysonNativeProductKernel C.2.2 V H) ((volume.restrict (uIcc C.1 C.2.1)).prod (volume.restrict (uIcc l u))) := by
    rw [hMeasure,hEq]
    exact hI
  simpa only [IntegrableOn,Measure.prod_restrict] using hNative

theorem physical_second_cap_product_integrable
    (H : ℂ → ℂ → ℂ) (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (U h l u : ℝ) (hh : 0 ≤ h) (hlu : l ≤ u) (e f reverse : Bool) :
    let C := physicalVerticalCap U h e reverse
    let V := if f then (c1DysonContourArc S hD hDC l u).conjugate else c1DysonContourArc S hD hDC l u
    let F := fun p : ℝ × ℝ => dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2)*
      H (dysonConjugateIf f (S p.2)) (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I))
    Integrable F ((volume.restrict (Icc 0 h)).prod (volume.restrict (Icc l u))) →
    IntegrableOn (dysonNativeProductKernel V C.2.2 H)
      (uIcc l u ×ˢ uIcc C.1 C.2.1) (volume.prod volume) := by
  intro C V F hI
  have hEq : dysonNativeProductKernel V C.2.2 H=fun p => F p.swap := by
    have hCapVelocity (y : ℝ) : C.2.2.velocity y=dysonConjugateIf e I := by
      cases reverse <;> cases e <;> rfl
    have hCapPath (y : ℝ) : C.2.2.path y=dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I) := by
      cases reverse <;> cases e <;> rfl
    have hCoreVelocity (r : ℝ) : V.velocity r=dysonConjugateIf f (deriv S r) := by cases f <;> rfl
    have hCorePath (r : ℝ) : V.path r=dysonConjugateIf f (S r) := by cases f <;> rfl
    funext p
    change V.velocity p.1*C.2.2.velocity p.2*H (V.path p.1) (C.2.2.path p.2)=F p.swap
    rw [hCapVelocity,hCapPath,hCoreVelocity,hCorePath]
    dsimp only [F,Prod.swap]
    ring
  have hMeasure : (volume.restrict (uIcc l u)).prod (volume.restrict (uIcc C.1 C.2.1))=
      (volume.restrict (Icc l u)).prod (volume.restrict (Icc 0 h)) := by
    rw [physical_vertical_cap_unoriented_interval U h e reverse hh,uIcc_of_le hlu]
  have hNative : Integrable (dysonNativeProductKernel V C.2.2 H) ((volume.restrict (uIcc l u)).prod (volume.restrict (uIcc C.1 C.2.1))) := by
    rw [hMeasure,hEq]
    exact hI.swap
  simpa only [IntegrableOn,Measure.prod_restrict] using hNative

theorem physical_cap_corner_product_integrable
    (H : ℂ → ℂ → ℂ) (U₁ h₁ U₂ h₂ : ℝ) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (e f reverse₁ reverse₂ : Bool) :
    let C := physicalVerticalCap U₁ h₁ e reverse₁
    let D := physicalVerticalCap U₂ h₂ f reverse₂
    let F := fun p : ℝ × ℝ => dysonConjugateIf e I*dysonConjugateIf f I*
      H (dysonConjugateIf e ((U₁:ℂ)+(p.1:ℂ)*I)) (dysonConjugateIf f ((U₂:ℂ)+(p.2:ℂ)*I))
    Integrable F ((volume.restrict (Icc 0 h₁)).prod (volume.restrict (Icc 0 h₂))) →
    IntegrableOn (dysonNativeProductKernel C.2.2 D.2.2 H)
      (uIcc C.1 C.2.1 ×ˢ uIcc D.1 D.2.1) (volume.prod volume) := by
  intro C D F hI
  have hEq : dysonNativeProductKernel C.2.2 D.2.2 H=F := by
    funext p
    cases reverse₁ <;> cases reverse₂ <;> cases e <;> cases f <;> rfl
  have hMeasure : (volume.restrict (uIcc C.1 C.2.1)).prod (volume.restrict (uIcc D.1 D.2.1))=
      (volume.restrict (Icc 0 h₁)).prod (volume.restrict (Icc 0 h₂)) := by
    rw [physical_vertical_cap_unoriented_interval U₁ h₁ e reverse₁ hh₁,
      physical_vertical_cap_unoriented_interval U₂ h₂ f reverse₂ hh₂]
  have hNative : Integrable (dysonNativeProductKernel C.2.2 D.2.2 H) ((volume.restrict (uIcc C.1 C.2.1)).prod (volume.restrict (uIcc D.1 D.2.1))) := by
    rw [hMeasure,hEq]
    exact hI
  simpa only [IntegrableOn,Measure.prod_restrict] using hNative

end
end AggarwalHuang
