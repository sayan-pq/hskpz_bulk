import AggarwalHuang.DysonMorseCompactKernel
import AggarwalHuang.DysonArcProductIntegrability

/-!
# Integrability of the actual finite native count-contour product

On any supplied native arcs having the actual globally patched paths, the
count integrand is genuinely integrable, with a finite bound derived from the
source and the compact parameter rectangle. No analytic estimate is assumed.
This does not assert a logarithmic global remainder bound.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def gaussianInverseHeatCountKernel (P : Polynomial ℂ) (t E : ℝ) (p : ℂ × ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand P t E
  (F p.2)⁻¹*deriv F p.1/(p.1-p.2)

theorem measurable_gaussianInverseHeatCountKernel (P : Polynomial ℂ) (t E : ℝ) :
    Measurable (gaussianInverseHeatCountKernel P t E) := by
  have hF := (differentiable_gaussianInverseHeatIntegrand P t E).continuous
  have hD := (differentiable_gaussianInverseHeatIntegrand P t E).differentiableOn.deriv isOpen_univ
  exact ((hF.measurable.comp measurable_snd).inv.mul
    ((continuousOn_univ.mp hD.continuousOn).measurable.comp measurable_fst)).div
      (measurable_fst.sub measurable_snd)

theorem exists_integrable_dysonMorse_native_count_product {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im=
      Real.pi*((k:ℝ)+1/2))
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {qa qb ra rb : ℝ} (hqa : 0 < qa) (hab : qa ≤ qb) (hcd : ra ≤ rb)
    (δ : DysonContourArc qa qb) (γ : DysonContourArc ra rb)
    (hδPath : EqOn δ.path (fun q => dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
      (stieltjesSpectralPoint u q)) (Icc qa qb))
    (hγPath : EqOn γ.path (fun r => dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
      (stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
        (mul_pos ht (criticalCount_pos m)) r)) (Icc ra rb)) :
    let K := gaussianInverseHeatCountKernel (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    let J := (Icc qa qb) ×ˢ (Icc ra rb)
    let H := J.indicator (fun p : ℝ × ℝ => δ.velocity p.1*γ.velocity p.2*K (δ.path p.1,γ.path p.2))
    ∃ C : ℝ,0 ≤ C ∧ Integrable H ((volume : Measure ℝ).prod volume) ∧
      γ.integral (fun z => δ.integral (fun w => K (w,z))) =
        ∫ p : ℝ × ℝ,H p ∂((volume : Measure ℝ).prod volume) ∧
      (∫ p : ℝ × ℝ,‖H p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        C*(∫ q in qa..qb,‖δ.velocity q‖)*(∫ r in ra..rb,‖γ.velocity r‖) := by
  intro K J H
  obtain ⟨C,hC,hBound⟩ := exists_bound_dysonMorsePatchedRawCountKernel_compact x ht hv hMass k hPhase
    G hG hSrc hTarget c hc hcRe hAsc hqa (qb := qb) (ra := ra) (rb := rb)
  have hK := measurable_gaussianInverseHeatCountKernel (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  have hActual (q : ℝ) (hq : q ∈ Icc qa qb) (r : ℝ) (hr : r ∈ Icc ra rb) :
      ‖K (δ.path q,γ.path r)‖ ≤ C := by
    rw [hδPath hq,hγPath hr]
    exact hBound (q,r) ⟨hq,hr⟩
  obtain ⟨hI,hL1⟩ := δ.integrable_product_of_bounded_kernel hab hcd γ K hK hC hActual
  exact ⟨C,hC,hI,δ.integral_integral_eq_rectangle hab hcd γ K hI,hL1⟩

end
end AggarwalHuang
