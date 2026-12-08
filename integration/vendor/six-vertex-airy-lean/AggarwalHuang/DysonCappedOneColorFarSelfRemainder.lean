import AggarwalHuang.DysonTwoColorCappedFarSelfCommonWindowBound
import AggarwalHuang.DysonCappedTwoColorSelfPairSplit

/-! # The actual far self contribution has only the explicitly retained same-color remainder -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

def dysonCappedOneColorFarSelfRemainder {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    {S : ℝ → ℂ} (G : VerticalGraph) {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) : ℂ :=
  nativeReflectedDividedDifferencePair C.leftArc C.leftArc (dysonGraphCountIntegrand x t E G)-
    nativeReflectedDividedDifferencePair C.rightArc C.rightArc (dysonGraphCountIntegrand x t E G)

def dysonCappedColoredFarSelfCombination {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    {S₁ S₂ : ℝ → ℂ} (GA GB : VerticalGraph) {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T) : ℂ :=
  nativeReflectedDividedDifferencePair C₁.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA)+
    nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA)-
    nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB)-
    nativeReflectedDividedDifferencePair C₂.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)

theorem eventually_dyson_capped_colored_far_self_remainder_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 8000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hOwn₁ : ∀ p,(D₁.graph.path (S₁ p).im).re<(S₁ p).re ↔ 0 < p)
    (hOwn₂ : ∀ p,(D₂.graph.path (S₂ p).im).re<(S₂ p).re ↔ 0 < p)
    {A : ℝ} (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hLeft₂ : Tendsto (fun p => (S₂ p).re) atBot atBot)
    (hRight₁ : Tendsto (fun p => (S₁ p).re) atTop atTop)
    (hRight₂ : Tendsto (fun p => (S₂ p).re) atTop atTop) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,
      ∀ (C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ cL cR : ℝ,
      DysonCommonCappedResidueWindow x S₁ S₂ D₁.graph D₂.graph r₁ r₂ T P cL cR C₁ C₂ →
      ‖dysonCappedColoredFarSelfCombination x t a b D₁.graph D₂.graph C₁ C₂-
        (dysonCappedOneColorFarSelfRemainder x t a D₁.graph C₁+
          dysonCappedOneColorFarSelfRemainder x t b D₂.graph C₂)‖ ≤ (10^35:ℝ)*(Real.log P)^5 := by
  intro r₁ r₂ a b
  have hBase := eventually_dyson_two_color_capped_far_self_difference_bound_of_common_window x hx ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hSD₁ hS₂ hSD₂
    hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb hLeft₂ hRight₁ hRight₂
  filter_upwards [hBase] with T hBase
  intro C₁ C₂ cL cR W
  have hExact := W.two_color_self_pair_split x ht a b C₁ C₂
    D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₁.reflection
    D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound D₂.reflection
  dsimp only at hExact
  have hEq : dysonCappedColoredFarSelfCombination x t a b D₁.graph D₂.graph C₁ C₂-
      (dysonCappedOneColorFarSelfRemainder x t a D₁.graph C₁+
        dysonCappedOneColorFarSelfRemainder x t b D₂.graph C₂)=
      nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc
        (fun z => I*dysonVerticalCountKernel x t a cR z-I*dysonVerticalCountKernel x t b cR z)+
      nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc
        (fun z => I*dysonVerticalCountKernel x t a cR z-I*dysonVerticalCountKernel x t b cR z) := by
    dsimp only [dysonCappedColoredFarSelfCombination,dysonCappedOneColorFarSelfRemainder]
    linear_combination hExact
  rw [hEq]
  exact hBase C₁ C₂ cL cR W

end
end AggarwalHuang
