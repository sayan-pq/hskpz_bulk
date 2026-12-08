import AggarwalHuang.DysonRegularPhysicalPieces

/-! # The actual physical cap, core, cap data give the exact capped native product -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_capped_native_integral_eq_nine_physical_pieces
    {a c d b A C D B : ℝ} (U : DysonContourArc a b) (V : DysonContourArc A B)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hAC : A < C) (hCD : C < D) (hDB : D < B)
    (S T : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T))
    {l₁ r₁ l₂ r₂ : ℝ} (hlr₁ : l₁ < r₁) (hlr₂ : l₂ < r₂)
    (z₁₀ z₁₁ z₂₀ z₂₁ : ℂ) (hz₁₀ : 0 < z₁₀.im) (hz₁₁ : 0 < z₁₁.im)
    (hz₂₀ : 0 < z₂₀.im) (hz₂₁ : 0 < z₂₁.im) (e f : Bool) :
    let P := dysonCappedPhysicalPieces S hS hSD l₁ r₁ z₁₀ z₁₁
    let Q := dysonCappedPhysicalPieces T hT hTD l₂ r₂ z₂₀ z₂₁
    ∀ (_hU : ∀ i,EqOn (fun q => (if e then (P i).2.2.conjugate else (P i).2.2).path
        (affineIntervalParameter (P i).1 (P i).2.1 (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i) q))
      U.path (Icc (threePieceIntervalLower a c d i) (threePieceIntervalUpper c d b i)))
      (_hV : ∀ i,EqOn (fun q => (if f then (Q i).2.2.conjugate else (Q i).2.2).path
        (affineIntervalParameter (Q i).1 (Q i).2.1 (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i) q))
      V.path (Icc (threePieceIntervalLower A C D i) (threePieceIntervalUpper C D B i)))
      (F : ℂ → ℂ → ℂ)
      (_hI : ∀ i j,IntegrableOn (dysonNativeProductKernel (if e then (P i).2.2.conjugate else (P i).2.2)
        (if f then (Q j).2.2.conjugate else (Q j).2.2) F)
        (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume)),
    Integrable (dysonNativeProductKernel U V F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc A B))) ∧
      U.integral (fun z => V.integral (F z))=
        ∑ i : Fin 3×Fin 3,(if e then (P i.1).2.2.conjugate else (P i.1).2.2).integral (fun z =>
          (if f then (Q i.2).2.2.conjugate else (Q i.2).2.2).integral (F z)) := by
  intro P Q hU hV F hI
  let R := fun i : Fin 3 => (⟨(P i).1,(P i).2.1,if e then (P i).2.2.conjugate else (P i).2.2⟩ : Σ l : ℝ,Σ r : ℝ,DysonContourArc l r)
  let W := fun i : Fin 3 => (⟨(Q i).1,(Q i).2.1,if f then (Q i).2.2.conjugate else (Q i).2.2⟩ : Σ l : ℝ,Σ r : ℝ,DysonContourArc l r)
  have hRP (i : Fin 3) : Differentiable ℝ (R i).2.2.path ∧ Continuous (deriv (R i).2.2.path) ∧
      ∀ r,deriv (R i).2.2.path r=(R i).2.2.velocity r :=
    dysonCappedPhysicalPieces_path_regular S hS hSD l₁ r₁ z₁₀ z₁₁ e i
  have hWQ (i : Fin 3) : Differentiable ℝ (W i).2.2.path ∧ Continuous (deriv (W i).2.2.path) ∧
      ∀ r,deriv (W i).2.2.path r=(W i).2.2.velocity r :=
    dysonCappedPhysicalPieces_path_regular T hT hTD l₂ r₂ z₂₀ z₂₁ f i
  have hRNe (i : Fin 3) : (R i).1 ≠ (R i).2.1 := by
    fin_cases i
    · exact hz₁₀.ne
    · exact hlr₁.ne
    · exact hz₁₁.ne'
  have hWNe (i : Fin 3) : (W i).1 ≠ (W i).2.1 := by
    fin_cases i
    · exact hz₂₀.ne
    · exact hlr₂.ne
    · exact hz₂₁.ne'
  exact U.product_integrable_integral_eq_regular_nine_pieces V hac hcd hdb hAC hCD hDB R W hRP hWQ hRNe hWNe hU hV F hI

end
end AggarwalHuang
