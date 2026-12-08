import AggarwalHuang.DysonCappedSelfPolarizationConnectors
import AggarwalHuang.DysonCappedSelfWeakPolarization

/-! # Actual source capped self polarization leaves only fixed core connectors -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3200000

theorem exists_dyson_source_capped_self_polarizations {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 8000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hOwnCut₁ : ∀ r,(D₁.graph.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(D₂.graph.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r)
    (hLeft₁ : Tendsto (fun p=>(S₁ p).re) atBot atBot)
    (hLeft₂ : Tendsto (fun p=>(S₂ p).re) atBot atBot)
    (hRight₁ : Tendsto (fun p=>(S₁ p).re) atTop atTop)
    (hRight₂ : Tendsto (fun p=>(S₂ p).re) atTop atTop) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let Ha := dysonGraphCountIntegrand x t (dysonGraphEdge t x u₁ v₁) D₁.graph
    let Hb := dysonGraphCountIntegrand x t (dysonGraphEdge t x u₂ v₂) D₂.graph
    ∃ CL CR : DysonContourArc 0 1,
      ‖nativeReflectedDividedDifferencePair CL CL Ha‖≤2000000 ∧
      ‖nativeReflectedDividedDifferencePair CR CR Hb‖≤2000000 ∧
      ∀ᶠ T : ℝ in atTop,
        ∀(C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
          (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
        (2*nativeReflectedDividedDifferencePair C₁.leftArc C₂.leftArc Ha=
          nativeReflectedDividedDifferencePair C₁.leftArc C₁.leftArc Ha+
          nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc Ha-
          nativeReflectedDividedDifferencePair CL CL Ha) ∧
        (2*nativeReflectedDividedDifferencePair C₂.rightArc C₁.rightArc Hb=
          nativeReflectedDividedDifferencePair C₂.rightArc C₂.rightArc Hb+
          nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc Hb-
          nativeReflectedDividedDifferencePair CR CR Hb) := by
  intro r₁ r₂ Ha Hb
  obtain ⟨CL,CR,hLS,hLE,hRS,hRE,hLM,hRM,hLB,hRB⟩ :=
    exists_dyson_capped_self_polarization_connectors x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hCenters D₁ D₂
      S₁ S₂ hS₁ hS₂ hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwnCut₁ hOwnCut₂
  refine ⟨CL,CR,hLB,hRB,?_⟩
  have hL₁ := hLeft₁.comp tendsto_neg_atTop_atBot
  have hL₂ := hLeft₂.comp tendsto_neg_atTop_atBot
  filter_upwards [hL₁.eventually (eventually_lt_atBot (-A)),hL₂.eventually (eventually_lt_atBot (-A)),
    hRight₁.eventually (eventually_gt_atTop A),hRight₂.eventually (eventually_gt_atTop A)] with T hL₁ hL₂ hR₁ hR₂
  intro C₁ C₂
  exact dyson_capped_far_self_weak_polarizations x ht _ _ D₁.graph D₂.graph
    D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₁.reflection
    D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound D₂.reflection C₁ C₂
    hUpper₁ hUpper₂ hX hL₁ hL₂ hR₁ hR₂ CL CR hLS hLE hRS hRE
    (fun q hq=>⟨(hLM q hq).1,(hLM q hq).2.1⟩)
    (fun q hq=>⟨(hRM q hq).1,(hRM q hq).2.2⟩)

end
end AggarwalHuang
