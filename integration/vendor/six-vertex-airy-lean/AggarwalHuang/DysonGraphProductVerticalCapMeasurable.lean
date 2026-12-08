import AggarwalHuang.DysonGraphProductCompactVerticalCap

/-! # The actual finite graph-product cap integral is measurable in its other pole -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem measurable_dysonGraphProduct_first_vertical_cap {n : ℕ} (x : Fin n → ℝ)
    (t a b U : ℝ) {h : ℝ} (hh : 0 ≤ h) (G₁ G₂ : VerticalGraph) (e : Bool) :
    let γ := (VerticalGraph.vertical U).arc 0 h
    Measurable (fun z₂ : ℂ => (if e then γ.conjugate else γ).integral
      (fun z₁ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂)) := by
  intro γ
  let K := fun q : ℂ×ℝ => dysonConjugateIf e I*
    dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ (dysonConjugateIf e (verticalLinePoint U q.2)) q.1
  have hLine : Measurable (fun q : ℂ×ℝ => verticalLinePoint U q.2) := by
    unfold verticalLinePoint
    fun_prop
  have hMap : Measurable (fun q : ℂ×ℝ => (dysonConjugateIf e (verticalLinePoint U q.2),q.1)) :=
    ((continuous_dysonConjugateIf e).measurable.comp hLine).prodMk measurable_fst
  have hK : Measurable K := ((measurable_dysonGraphTwoPoleOuterKernel x t a b G₁ G₂).comp hMap).const_mul _
  have hIntegral : StronglyMeasurable (fun z₂ : ℂ => ∫ y,K (z₂,y) ∂volume.restrict (Ioc (0:ℝ) h)) :=
    hK.stronglyMeasurable.integral_prod_right'
  have hEq : (fun z₂ : ℂ => (if e then γ.conjugate else γ).integral
      (fun z₁ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂))=
      (fun z₂ => ∫ y,K (z₂,y) ∂volume.restrict (Ioc (0:ℝ) h)) := by
    funext z₂
    cases e <;> simp only [γ,K,DysonContourArc.integral,DysonContourArc.conjugate,
      VerticalGraph.arc,VerticalGraph.vertical,dysonConjugateIf,Bool.false_eq_true,↓reduceIte,
      intervalIntegral.integral_of_le hh]
  rw [hEq]
  exact hIntegral.measurable

end
end AggarwalHuang
