import AggarwalHuang.DysonWholeRadialGraphProductCap
import AggarwalHuang.DysonDescentGraphRadialAvoidance

/-! # Genuine retained descent graphs discharge every radial cap crossing condition -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_radial_cap_native_integral_eq {n : ℕ} (x : Fin n → ℝ)
    (t a b U h l u : ℝ) (G₁ G₂ : VerticalGraph) (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (e f : Bool) :
    let cap := (VerticalGraph.vertical U).arc 0 h
    let core := c1DysonContourArc S hDiff hDeriv l u
    (if e then cap.conjugate else cap).integral (fun z₁ =>
      (if f then core.conjugate else core).integral (fun z₂ =>
        dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂))=
      ∫ y in (0:ℝ)..h,∫ r in l..u,dysonRadialVerticalCapKernel x t a b U G₁ G₂ S e f (r,y) := by
  intro cap core
  cases e <;> cases f <;> simp only [cap,core,DysonContourArc.integral,DysonContourArc.conjugate,
    VerticalGraph.arc,VerticalGraph.vertical,c1DysonContourArc,dysonRadialVerticalCapKernel,dysonConjugateIf,
    Bool.false_eq_true,↓reduceIte]
  all_goals
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    ring

theorem tendsto_canonical_dyson_radial_graphProduct_cap_any_cutoffs_zero {m : ℕ}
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
    (e f : Bool) (l u : Ioi (0:ℝ) → ℝ) (hlu : ∀ q,l q ≤ u q) :
    Tendsto (fun q =>
      let cap := (VerticalGraph.vertical (Z q).re).arc 0 (Z q).im
      let core := c1DysonContourArc S hDiff hDeriv (l q) (u q)
      (if e then cap.conjugate else cap).integral (fun z₁ =>
        (if f then core.conjugate else core).integral (fun z₂ => dysonGraphTwoPoleOuterKernel x t
          (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) D₁.graph D₂.graph z₁ z₂)))
      atTop (𝓝 0) := by
  have hκ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hOff₁ := D₁.ae_avoids_own_radial_ascent S hSUpper hSPhase volume f
  have hOff₂ := D₂.ae_avoids_other_radial_ascent hab.symm (show ‖dysonSaddleHessian x u₁ v₁‖/2 ≠ 0 by positivity)
    S hSUpper (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁))
    (fun r => by simpa only [div_mul_eq_mul_div] using hSPhase r) volume f
  have h := tendsto_dyson_radial_graphProduct_cap_any_cutoffs_zero x ht hκ
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) A hSource D₁.graph D₂.graph
    D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound
    offset (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)) Z hUpper hPhase
    S hDiff hDeriv hSUpper hSPhase e f hOff₁ hOff₂ l u hlu
  simpa only [dyson_radial_cap_native_integral_eq] using h

end
end AggarwalHuang
