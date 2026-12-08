import AggarwalHuang.DysonNativeOuterAscentMovingEndpointLogIntegral
import AggarwalHuang.DysonRadialRemoteEndpointParameter

/-! # Actual remote radial endpoints have vanishing full-reflection logarithm terms -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_descentGraph_radial_outer_ascent_moving_endpoint_log_integral_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (Ga : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Sa : ℝ → ℂ) (hSa : Continuous Sa) (hSaU : ∀ r,0 < (Sa r).im)
    (hSaP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sa r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (Sb : ℝ → ℂ) (hDiff : Differentiable ℝ Sb) (hZero : Sb 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (Sb r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (endpointLeft left : Bool) (E : ℝ)
    (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (f : Bool) :
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    let K := fun T => radialMovingEndpointGraphCountKernel x t E Ga.graph Sb
      (Sa (if endpointLeft then -T else T)) f
    (∀ᶠ T in atTop,IntegrableOn (K T) (radialFarArm R left) volume) ∧
    Tendsto (fun T => ∫ r in radialFarArm R left,‖K T r‖) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ r in radialFarArm R left,K T r) atTop (𝓝 0) := by
  intro R K
  obtain ⟨Z,q,hZU,hZP,hq,hEq⟩ := dyson_radial_remote_endpoint_ascent_reparametrization x hv₂
    Sa hSa hSaU hSaP endpointLeft
  have hBase := dyson_descentGraph_native_outer_ascent_moving_endpoint_log_integral_tendsto_zero x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga Z hZU hZP
    Sb hDiff hZero hUpper hPhase left E hE f
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hq.eventually hBase.1,hEq] with T hI hEnd
    simpa only [hEnd,K] using hI
  · apply (hBase.2.1.comp hq).congr'
    filter_upwards [hEq] with T hEnd
    simp only [Function.comp_apply,hEnd,K,R]
  · apply (hBase.2.2.comp hq).congr'
    filter_upwards [hEq] with T hEnd
    simp only [Function.comp_apply,hEnd,K,R]

end
end AggarwalHuang
