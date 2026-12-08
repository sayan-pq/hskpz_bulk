import AggarwalHuang.DysonCanonicalGraphProductInnerCap

/-! # Actual cap bounds are uniform in both native core cutoffs and both contour orders -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem exists_canonical_dyson_cap_radial_uniform_height_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (hab : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=offset+(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hSUpper : ∀ r,0 < (S r).im)
    (hSPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (e f : Bool) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ q in atTop,∀ l u : ℝ,l ≤ u →
      let cap := (VerticalGraph.vertical (Z q).re).arc 0 (Z q).im
      let core := c1DysonContourArc S hDiff hDeriv l u
      let F := dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph
      ‖(if e then cap.conjugate else cap).integral (fun z₁ => (if f then core.conjugate else core).integral (F z₁))‖ ≤ C*(Z q).im ∧
      ‖(if f then core.conjugate else core).integral (fun z₂ => (if e then cap.conjugate else cap).integral (fun z₁ => F z₁ z₂))‖ ≤ C*(Z q).im := by
  have hκ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hOff₁ := D₁.ae_avoids_own_radial_ascent S hSUpper hSPhase volume f
  have hOff₂ := D₂.ae_avoids_other_radial_ascent hab.symm (show ‖dysonSaddleHessian x u₁ v₁‖/2 ≠ 0 by positivity)
    S hSUpper (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁))
    (fun r => by simpa only [div_mul_eq_mul_div] using hSPhase r) volume f
  obtain ⟨C,hC,hBound⟩ := exists_dyson_whole_radial_graphProduct_cap_bound x ht hκ
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) A hSource D₁.graph D₂.graph
    D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound
    offset (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)) Z hUpper hPhase
    S hDiff hDeriv hSUpper hSPhase e f hOff₁ hOff₂
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound] with q hq l u hlu
  dsimp only
  have hOuter : ‖(if e then ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).conjugate
      else (VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral (fun z₁ =>
        (if f then (c1DysonContourArc S hDiff hDeriv l u).conjugate else c1DysonContourArc S hDiff hDeriv l u).integral
          (fun z₂ => dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph z₁ z₂))‖ ≤ C*(Z q).im := by
    rw [dyson_radial_cap_native_integral_eq]
    exact hq.2.2 l u hlu
  refine ⟨hOuter,?_⟩
  rw [←dyson_radial_cap_native_integral_swap_of_integrable x t (dysonGraphEdge t x u₁ v₁)
    (dysonGraphEdge t x u₂ v₂) (Z q).re (Z q).im l u D₁.graph D₂.graph S hDiff hDeriv e f (hUpper q).le hlu hq.1]
  exact hOuter

end
end AggarwalHuang
