import AggarwalHuang.DysonSecondCloseCapActualPiece
import AggarwalHuang.DysonFarLeftSecondCapNativeIntegral

/-! # The actual native close-cap mask in physical cap/core coordinates -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def closingNativeOuterRegion (S : ℝ → ℂ) (T : ℝ) (left : Bool) (L : ℝ) : Set ℝ :=
  Icc (-T) T ∩ S ⁻¹' realClosingStrip left L

theorem measurableSet_closingNativeOuterRegion (S : ℝ → ℂ) (hS : Continuous S)
    (T : ℝ) (left : Bool) (L : ℝ) : MeasurableSet (closingNativeOuterRegion S T left L) := by
  have hR : MeasurableSet (realClosingStrip left L) := by
    cases left
    · exact measurableSet_le measurable_const Complex.measurable_re
    · exact measurableSet_le Complex.measurable_re measurable_const
  exact measurableSet_Icc.inter (hR.preimage hS.measurable)

theorem closing_strip_cap_core_indicator_eq
    (H : ℂ → ℂ → ℂ) (S : ℝ → ℂ) (hD : Differentiable ℝ S) (hDC : Continuous (deriv S))
    (U h T L : ℝ) (e f left : Bool)
    (hSide : if left then U ≤ -L else L ≤ U) :
    let C := if e then ((VerticalGraph.vertical U).arc 0 h).conjugate else (VerticalGraph.vertical U).arc 0 h
    let A := if f then (c1DysonContourArc S hD hDC (-T) T).conjugate else c1DysonContourArc S hD hDC (-T) T
    let R := realClosingStrip left L
    let K := (R ×ˢ R).indicator (fun z : ℂ × ℂ => H z.1 z.2)
    ((Icc 0 h) ×ˢ (Icc (-T) T)).indicator
      (fun p : ℝ × ℝ => C.velocity p.1*A.velocity p.2*K (C.path p.1,A.path p.2))=
      ((Icc 0 h) ×ˢ (closingNativeOuterRegion S T left L)).indicator
        (fun p : ℝ × ℝ => dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2)*
          H (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I)) (dysonConjugateIf f (S p.2))) := by
  intro C A R K
  have hCap (y : ℝ) : C.path y ∈ R := by
    cases left <;> cases e <;>
      simpa only [C,R,realClosingStrip,DysonContourArc.conjugate,VerticalGraph.arc,VerticalGraph.vertical,
        verticalLinePoint_re,Complex.conj_re,Bool.false_eq_true,if_false,if_true,mem_setOf_eq] using hSide
  have hOuter (r : ℝ) : A.path r ∈ R ↔ S r ∈ R := by
    cases left <;> cases f <;> rfl
  have hCapPath (y : ℝ) : C.path y=dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I) := by cases e <;> rfl
  have hCapVelocity (y : ℝ) : C.velocity y=dysonConjugateIf e I := by cases e <;> rfl
  have hOuterPath (r : ℝ) : A.path r=dysonConjugateIf f (S r) := by cases f <;> rfl
  have hOuterVelocity (r : ℝ) : A.velocity r=dysonConjugateIf f (deriv S r) := by cases f <;> rfl
  funext p
  have hRect : p ∈ (Icc 0 h) ×ˢ (Icc (-T) T) ↔ p.1 ∈ Icc 0 h ∧ p.2 ∈ Icc (-T) T := Iff.rfl
  have hRegion : p ∈ (Icc 0 h) ×ˢ closingNativeOuterRegion S T left L ↔
      p.1 ∈ Icc 0 h ∧ p.2 ∈ Icc (-T) T ∧ S p.2 ∈ R := Iff.rfl
  have hPair : (C.path p.1,A.path p.2) ∈ R ×ˢ R ↔ S p.2 ∈ R := by
    change C.path p.1 ∈ R ∧ A.path p.2 ∈ R ↔ _
    simp only [hCap,hOuter,true_and]
  by_cases h₁ : p.1 ∈ Icc 0 h <;> by_cases h₂ : p.2 ∈ Icc (-T) T <;> by_cases h₃ : S p.2 ∈ R
  all_goals simp only [K,Set.indicator,hRect,hRegion,hPair,h₁,h₂,h₃,
    and_true,and_false,if_true,if_false,mul_zero]
  all_goals simp only [hCapPath,hCapVelocity,hOuterPath,hOuterVelocity]

end
end AggarwalHuang
