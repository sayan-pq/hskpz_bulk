import AggarwalHuang.DysonTwoColorCappedFarSelfDifferenceBound
import AggarwalHuang.DysonSaddleSourceBounds

/-! # The source common exterior window already contains every required local count disk -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem eventually_dyson_two_color_capped_far_self_difference_bound_of_common_window {m : ℕ}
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
    ∀ᶠ T : ℝ in atTop,
      ∀ (C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ cL cR : ℝ,
      DysonCommonCappedResidueWindow x S₁ S₂ D₁.graph D₂.graph r₁ r₂ T P cL cR C₁ C₂ →
      ‖nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc
          (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₁ v₁) cR z-
            I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₂ v₂) cR z)+
        nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc
          (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₁ v₁) cR z-
            I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₂ v₂) cR z)‖ ≤ (10^35:ℝ)*(Real.log P)^5 := by
  intro r₁ r₂
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hSmall := dyson_mixed_intrinsic_cutoff_radii_comparable x ht hv₁ hv₂ hMass₁ hMass₂ k k
    hBand₁ hBand₂ hP' hInv hShift.le hCenters
  have hNorm₁ := norm_dysonSaddle_le_two_commonCap x ht hv₁ hMass₁ hX hP0.le hN hT hAP
  have hNorm₂ := norm_dysonSaddle_le_two_commonCap x ht hv₂ hMass₂ hX hP0.le hN hT hAP
  have hU₁ := (Complex.abs_re_le_norm (stieltjesSpectralPoint u₁ v₁)).trans hNorm₁
  have hU₂ := (Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂)).trans hNorm₂
  have hV₁ := (Complex.im_le_norm (stieltjesSpectralPoint u₁ v₁)).trans hNorm₁
  have hV₂ := (Complex.im_le_norm (stieltjesSpectralPoint u₂ v₂)).trans hNorm₂
  simp only [stieltjesSpectralPoint_re] at hU₁ hU₂
  simp only [stieltjesSpectralPoint_im] at hV₁ hV₂
  have hr₁ : r₁ ≤ v₁/10000 := hSmall.2.2.2.2.1
  have hr₂ : r₂ ≤ v₂/10000 := hSmall.2.2.2.2.2
  have hL₁ : -3*P<u₁-4*r₁ := by linarith only [(abs_le.mp hU₁).1,hV₁,hr₁,hP0]
  have hL₂ : -3*P<u₂-4*r₂ := by linarith only [(abs_le.mp hU₂).1,hV₂,hr₂,hP0]
  have hR₁ : u₁+8*r₁<3*P := by linarith only [(abs_le.mp hU₁).2,hV₁,hr₁,hP0]
  have hR₂ : u₂+8*r₂<3*P := by linarith only [(abs_le.mp hU₂).2,hV₂,hr₂,hP0]
  have hBase := eventually_dyson_two_color_capped_far_self_difference_bound x hx ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hSD₁ hS₂ hSD₂
    hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb hLeft₂ hRight₁ hRight₂
  filter_upwards [hBase] with T hBase
  intro C₁ C₂ cL cR W
  exact hBase C₁ C₂ cL cR (W.left.trans hL₁) (W.left.trans hL₂) (hR₁.trans W.right) (hR₂.trans W.right) W

end
end AggarwalHuang
