import AggarwalHuang.DysonMixedResidueTailBound
import AggarwalHuang.DysonHalfPhaseWindowSaddleData

/-!
# Half-quantile window data give both logarithmic residue-tail rates

Quarter-band control and nearby saddle distances are derived from the
actual reference half phase. The only contour inputs are genuine graph
and ascent properties that have already been constructed.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000

theorem dyson_halfPhase_window_residue_tail_limits_log_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ A P B : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| = (10000*P^10)⁻¹)
    (G : VerticalGraph) (hBound : ∀ y, |(G.path y).re| ≤ B)
    (hSaddle : G.path v₁ = stieltjesSpectralPoint u₁ v₁)
    (hGraph : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hDeriv₁ : Continuous (deriv S₁)) (hDeriv₂ : Continuous (deriv S₂))
    (hZero₁ : S₁ 0 = stieltjesSpectralPoint u₁ v₁)
    (hUpper₁ : ∀ r, 0 < (S₁ r).im) (hUpper₂ : ∀ r, 0 < (S₂ r).im)
    (hPhase₁ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hRight₁ : Tendsto (fun r => (S₁ r).re) atTop atTop)
    (hLeft₁ : Tendsto (fun r => (S₁ r).re) atBot atBot)
    (hRight₂ : Tendsto (fun r => (S₂ r).re) atTop atTop)
    (hLeft₂ : Tendsto (fun r => (S₂ r).re) atBot atBot)


    (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hWindow₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hWindow₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u v| ≤ 1/(24*P^4)) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let δ := (10000*P^10)⁻¹/t
    let Lplain := -curveLogDistanceRatio (S₂ (-r₂)) (S₁ r₁)
    let Lexp := (curveExponentialPrimitiveReflectionDifference δ (S₂ r₂) (S₁ (-r₁))).re
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc S₂ hDiff₂ hDeriv₂ (-R) (-r₂)
      let η := c1DysonContourArc S₁ hDiff₁ hDeriv₁ r₁ R
      (γ.integral (fun z => η.integral (fun w => (z-w)⁻¹^2))-
        γ.integral (fun z => η.conjugate.integral (fun w => (z-w)⁻¹^2))).re)
      atTop (𝓝 Lplain) ∧ |Lplain| ≤ 19*Real.log P ∧
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc S₂ hDiff₂ hDeriv₂ r₂ R
      let η := c1DysonContourArc S₁ hDiff₁ hDeriv₁ (-R) (-r₁)
      (γ.integral (fun z => η.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))-
        γ.integral (fun z => η.conjugate.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))).re)
      atTop (𝓝 Lexp) ∧ |Lexp| ≤ 1000*Real.log P := by
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨hBand₂,hBand₁,hCentersSwap⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hv₂ hv₁ hMass₂ hMass₁ rfl rfl hP1 hN hInv hOrder hWindow₂ hWindow₁
  have hCenters : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| := by
    rw [norm_sub_rev,abs_sub_comm]
    exact hCentersSwap
  exact dyson_mixed_residue_tail_limits_log_bound x ht hv₁ hv₂ hMass₁ hMass₂ hP hN hT hInv
    hA hAP hX ha hb hShift G hBound hSaddle hGraph S₁ S₂ hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hZero₁
    hUpper₁ hUpper₂ hPhase₁ hPhase₂ hRight₁ hLeft₁ hRight₂ hLeft₂ k k hBand₁ hBand₂ hOrder hCenters

end
end AggarwalHuang
