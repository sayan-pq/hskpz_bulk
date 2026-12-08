import AggarwalHuang.DysonMorseCrossCompactKernel

/-!
# Integrability of the actual finite cross-conjugate native count product

Whenever the native arcs have the actual patched vertical and conjugate
boundary paths, compact continuity supplies a finite bound and genuine
product integrability. Both velocities enter the product and the Fubini
identity. No phase quantization condition is needed.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem exists_integrable_dysonMorse_native_cross_count_product {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {qa qb ra rb : ℝ} (hqa : 0 < qa) (hab : qa ≤ qb) (hcd : ra ≤ rb)
    (δ : DysonContourArc qa qb) (γ : DysonContourArc ra rb)
    (hδPath : EqOn δ.path (fun q => dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
      (stieltjesSpectralPoint u q)) (Icc qa qb))
    (hγPath : EqOn γ.path (fun r => conj (dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
      (stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
        (mul_pos ht (criticalCount_pos m)) r))) (Icc ra rb)) :
    let K := gaussianInverseHeatCountKernel (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    let J := (Icc qa qb) ×ˢ (Icc ra rb)
    let H := J.indicator (fun p : ℝ × ℝ => δ.velocity p.1*γ.velocity p.2*K (δ.path p.1,γ.path p.2))
    ∃ C : ℝ,0 ≤ C ∧ Integrable H ((volume : Measure ℝ).prod volume) ∧
      γ.integral (fun z => δ.integral (fun w => K (w,z))) =
        ∫ p : ℝ × ℝ,H p ∂((volume : Measure ℝ).prod volume) ∧
      (∫ p : ℝ × ℝ,‖H p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        C*(∫ q in qa..qb,‖δ.velocity q‖)*(∫ r in ra..rb,‖γ.velocity r‖) := by
  intro K J H
  obtain ⟨C,hC,hBound⟩ := exists_bound_dysonMorsePatchedCrossRawCountKernel_compact x ht hv hMass
    G hG hSrc hTarget c hc hAsc hqa (qb := qb) (ra := ra) (rb := rb)
  have hK := measurable_gaussianInverseHeatCountKernel (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  have hActual (q : ℝ) (hq : q ∈ Icc qa qb) (r : ℝ) (hr : r ∈ Icc ra rb) :
      ‖K (δ.path q,γ.path r)‖ ≤ C := by
    rw [hδPath hq,hγPath hr]
    exact hBound (q,r) ⟨hq,hr⟩
  obtain ⟨hI,hL1⟩ := δ.integrable_product_of_bounded_kernel hab hcd γ K hK hC hActual
  exact ⟨C,hC,hI,δ.integral_integral_eq_rectangle hab hcd γ K hI,hL1⟩

end
end AggarwalHuang
