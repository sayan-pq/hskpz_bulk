import AggarwalHuang.OrientedNativeProductNorm
import AggarwalHuang.DysonPhysicalCappedPieces

/-! # Actual physical closing-cap orientations preserve the native absolute-mass bounds -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def physicalVerticalCap (U h : ℝ) (e reverse : Bool) : Σ a : ℝ,Σ b : ℝ,DysonContourArc a b :=
  if reverse then ⟨h,0,if e then ((VerticalGraph.vertical U).arc h 0).conjugate else (VerticalGraph.vertical U).arc h 0⟩
  else ⟨0,h,if e then ((VerticalGraph.vertical U).arc 0 h).conjugate else (VerticalGraph.vertical U).arc 0 h⟩

theorem physical_vertical_cap_unoriented_interval (U h : ℝ) (e reverse : Bool) (hh : 0 ≤ h) :
    uIcc (physicalVerticalCap U h e reverse).1 (physicalVerticalCap U h e reverse).2.1=Icc 0 h := by
  cases reverse
  · change uIcc 0 h=Icc 0 h
    exact uIcc_of_le hh
  · change uIcc h 0=Icc 0 h
    exact uIcc_of_ge hh

theorem physical_first_cap_integral_norm_le
    (H : ℂ → ℂ → ℂ) (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (U h l u : ℝ) (hh : 0 ≤ h) (hlu : l ≤ u) (e f reverse : Bool) :
    let C := physicalVerticalCap U h e reverse
    let V := if f then (c1DysonContourArc S hD hDC l u).conjugate else c1DysonContourArc S hD hDC l u
    let F := fun p : ℝ × ℝ => dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2)*
      H (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I)) (dysonConjugateIf f (S p.2))
    Integrable F ((volume.restrict (Icc 0 h)).prod (volume.restrict (Icc l u))) →
    ‖C.2.2.integral (fun w => V.integral (H w))‖ ≤
      ∫ p,‖F p‖ ∂(volume.restrict (Icc 0 h)).prod (volume.restrict (Icc l u)) := by
  intro C V F hI
  have hEq : dysonNativeProductKernel C.2.2 V H=F := by
    funext p
    cases reverse <;> cases e <;> cases f <;> rfl
  have hMeasure : (volume.restrict (uIcc C.1 C.2.1)).prod (volume.restrict (uIcc l u))=
      (volume.restrict (Icc 0 h)).prod (volume.restrict (Icc l u)) := by
    rw [physical_vertical_cap_unoriented_interval U h e reverse hh,uIcc_of_le hlu]
  have h := C.2.2.norm_double_integral_le_native_mass V H (by rw [hMeasure,hEq];exact hI)
  simpa only [hEq,hMeasure] using h

theorem physical_second_cap_integral_norm_le
    (H : ℂ → ℂ → ℂ) (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (U h l u : ℝ) (hh : 0 ≤ h) (hlu : l ≤ u) (e f reverse : Bool) :
    let C := physicalVerticalCap U h e reverse
    let V := if f then (c1DysonContourArc S hD hDC l u).conjugate else c1DysonContourArc S hD hDC l u
    let F := fun p : ℝ × ℝ => dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2)*
      H (dysonConjugateIf f (S p.2)) (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I))
    Integrable F ((volume.restrict (Icc 0 h)).prod (volume.restrict (Icc l u))) →
    ‖V.integral (fun w => C.2.2.integral (H w))‖ ≤
      ∫ p,‖F p‖ ∂(volume.restrict (Icc 0 h)).prod (volume.restrict (Icc l u)) := by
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
  have h := V.norm_double_integral_le_native_mass C.2.2 H (by rw [hMeasure,hEq];exact hI.swap)
  rw [hMeasure,hEq] at h
  exact h.trans_eq (integral_prod_swap (fun p => ‖F p‖))

theorem physical_cap_corner_integral_norm_le
    (H : ℂ → ℂ → ℂ) (U₁ h₁ U₂ h₂ : ℝ) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (e f reverse₁ reverse₂ : Bool) :
    let C := physicalVerticalCap U₁ h₁ e reverse₁
    let D := physicalVerticalCap U₂ h₂ f reverse₂
    let F := fun p : ℝ × ℝ => dysonConjugateIf e I*dysonConjugateIf f I*
      H (dysonConjugateIf e ((U₁:ℂ)+(p.1:ℂ)*I)) (dysonConjugateIf f ((U₂:ℂ)+(p.2:ℂ)*I))
    Integrable F ((volume.restrict (Icc 0 h₁)).prod (volume.restrict (Icc 0 h₂))) →
    ‖C.2.2.integral (fun w => D.2.2.integral (H w))‖ ≤
      ∫ p,‖F p‖ ∂(volume.restrict (Icc 0 h₁)).prod (volume.restrict (Icc 0 h₂)) := by
  intro C D F hI
  have hEq : dysonNativeProductKernel C.2.2 D.2.2 H=F := by
    funext p
    cases reverse₁ <;> cases reverse₂ <;> cases e <;> cases f <;> rfl
  have hMeasure : (volume.restrict (uIcc C.1 C.2.1)).prod (volume.restrict (uIcc D.1 D.2.1))=
      (volume.restrict (Icc 0 h₁)).prod (volume.restrict (Icc 0 h₂)) := by
    rw [physical_vertical_cap_unoriented_interval U₁ h₁ e reverse₁ hh₁,
      physical_vertical_cap_unoriented_interval U₂ h₂ f reverse₂ hh₂]
  have h := C.2.2.norm_double_integral_le_native_mass D.2.2 H (by rw [hMeasure,hEq];exact hI)
  simpa only [hEq,hMeasure] using h

end
end AggarwalHuang
