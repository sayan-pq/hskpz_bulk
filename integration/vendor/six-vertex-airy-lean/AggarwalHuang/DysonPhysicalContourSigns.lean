import AggarwalHuang.DysonPhysicalCappedPieces

/-! # Reversing a physical right cap gives the exact native contour sign -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem DysonContourArc.integral_const_mul_any {a b : ℝ} (U : DysonContourArc a b)
    (c : ℂ) (F : ℂ → ℂ) : U.integral (fun z => c*F z)=c*U.integral F := by
  unfold DysonContourArc.integral
  simp_rw [mul_left_comm (U.velocity _) c]
  exact intervalIntegral.integral_const_mul c _

theorem reflected_vertical_arc_integral_reverse (U h : ℝ) (e : Bool) (F : ℂ → ℂ) :
    (if e then ((VerticalGraph.vertical U).arc h 0).conjugate else (VerticalGraph.vertical U).arc h 0).integral F=
      -(if e then ((VerticalGraph.vertical U).arc 0 h).conjugate else (VerticalGraph.vertical U).arc 0 h).integral F := by
  cases e <;> exact intervalIntegral.integral_symm _ _

def dysonUpwardPhysicalPieces (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (l u : ℝ) (zLeft zRight : ℂ) :
    Fin 3 → (Σ a : ℝ,Σ b : ℝ,DysonContourArc a b) :=
  ![⟨0,zLeft.im,(VerticalGraph.vertical zLeft.re).arc 0 zLeft.im⟩,
    ⟨l,u,c1DysonContourArc S hDiff hDeriv l u⟩,
    ⟨0,zRight.im,(VerticalGraph.vertical zRight.re).arc 0 zRight.im⟩]

def dysonPhysicalPieceCoefficient (i : Fin 3) : ℂ := ![1,1,-1] i

theorem dysonPhysicalPiece_integral_eq_coefficient (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (l u : ℝ) (zLeft zRight : ℂ) (e : Bool) (F : ℂ → ℂ) (i : Fin 3) :
    let P := dysonCappedPhysicalPieces S hDiff hDeriv l u zLeft zRight
    let Q := dysonUpwardPhysicalPieces S hDiff hDeriv l u zLeft zRight
    (if e then (P i).2.2.conjugate else (P i).2.2).integral F=
      dysonPhysicalPieceCoefficient i*(if e then (Q i).2.2.conjugate else (Q i).2.2).integral F := by
  fin_cases i
  · change _=1*_
    rw [one_mul]
    rfl
  · change _=1*_
    rw [one_mul]
    rfl
  · change (if e then ((VerticalGraph.vertical zRight.re).arc zRight.im 0).conjugate
      else (VerticalGraph.vertical zRight.re).arc zRight.im 0).integral F=
        (-1:ℂ)*(if e then ((VerticalGraph.vertical zRight.re).arc 0 zRight.im).conjugate
          else (VerticalGraph.vertical zRight.re).arc 0 zRight.im).integral F
    rw [reflected_vertical_arc_integral_reverse]
    ring

theorem dysonPhysicalPiece_double_integral_eq_coefficients
    (S T : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T))
    (l₁ r₁ l₂ r₂ : ℝ) (z₁₀ z₁₁ z₂₀ z₂₁ : ℂ) (e f : Bool) (F : ℂ → ℂ → ℂ) (i j : Fin 3) :
    let P := dysonCappedPhysicalPieces S hS hSD l₁ r₁ z₁₀ z₁₁
    let Q := dysonCappedPhysicalPieces T hT hTD l₂ r₂ z₂₀ z₂₁
    let R := dysonUpwardPhysicalPieces S hS hSD l₁ r₁ z₁₀ z₁₁
    let W := dysonUpwardPhysicalPieces T hT hTD l₂ r₂ z₂₀ z₂₁
    (if e then (P i).2.2.conjugate else (P i).2.2).integral (fun z =>
      (if f then (Q j).2.2.conjugate else (Q j).2.2).integral (F z))=
      (dysonPhysicalPieceCoefficient i*dysonPhysicalPieceCoefficient j)*
        (if e then (R i).2.2.conjugate else (R i).2.2).integral (fun z =>
          (if f then (W j).2.2.conjugate else (W j).2.2).integral (F z)) := by
  dsimp only
  rw [dysonPhysicalPiece_integral_eq_coefficient]
  simp_rw [dysonPhysicalPiece_integral_eq_coefficient]
  rw [DysonContourArc.integral_const_mul_any]
  ring


def dysonPhysicalContourProductTerm
    (S T : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T))
    (l₁ r₁ l₂ r₂ : ℝ) (z₁₀ z₁₁ z₂₀ z₂₁ : ℂ) (e f : Bool) (F : ℂ → ℂ → ℂ) (i j : Fin 3) : ℂ :=
  let P := dysonCappedPhysicalPieces S hS hSD l₁ r₁ z₁₀ z₁₁
  let Q := dysonCappedPhysicalPieces T hT hTD l₂ r₂ z₂₀ z₂₁
  (if e then (P i).2.2.conjugate else (P i).2.2).integral (fun z =>
    (if f then (Q j).2.2.conjugate else (Q j).2.2).integral (F z))

def dysonUpwardContourProductTerm
    (S T : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T))
    (l₁ r₁ l₂ r₂ : ℝ) (z₁₀ z₁₁ z₂₀ z₂₁ : ℂ) (e f : Bool) (F : ℂ → ℂ → ℂ) (i j : Fin 3) : ℂ :=
  let P := dysonUpwardPhysicalPieces S hS hSD l₁ r₁ z₁₀ z₁₁
  let Q := dysonUpwardPhysicalPieces T hT hTD l₂ r₂ z₂₀ z₂₁
  (if e then (P i).2.2.conjugate else (P i).2.2).integral (fun z =>
    (if f then (Q j).2.2.conjugate else (Q j).2.2).integral (F z))

end
end AggarwalHuang
