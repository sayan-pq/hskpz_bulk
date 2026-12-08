import AggarwalHuang.DysonMixedOppositeArmResidueLimit
import AggarwalHuang.DysonMixedExponentialResidueLimit
import AggarwalHuang.DysonSmallAscentResidueCorners
import AggarwalHuang.DysonResidueRadialCutoff

/-!
# Both opposite-arm residue tails have a proved logarithmic signed limit

The radial cutoffs are chosen internally to have phase P⁻². The two
improper identities and the actual small-phase separation bounds then
control both surviving corners. No tail-rate conclusion is assumed.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000

theorem dyson_mixed_residue_tail_limits_log_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P B : ℝ}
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

    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hCenters : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|) :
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
  intro r₁ r₂ δ Lplain Lexp
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨hr₁,hCut₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hCut₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change ‖dysonSaddleHessian x u₁ v₁‖*r₁^2/2=(P^2)⁻¹ at hCut₁
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hCut₂
  have hδ : 0 < δ := by dsimp only [δ];positivity
  have hShiftSwap : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|=(10000*P^10)⁻¹ := by
    rw [abs_sub_comm];exact hShift
  have hCentersSwap : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| := by
    rw [norm_sub_rev,abs_sub_comm]
    exact hCenters
  have hCorner (r s : ℝ) (hR : ‖dysonSaddleHessian x u₂ v₂‖*r^2/2=(P^2)⁻¹)
      (hS : ‖dysonSaddleHessian x u₁ v₁‖*s^2/2=(P^2)⁻¹) :
      |curveLogDistanceRatio (S₂ r) (S₁ s)| ≤ 19*Real.log P ∧
      ‖curveExponentialPrimitiveReflectionDifference δ (S₂ r) (S₁ s)‖ ≤ 1000*Real.log P := by
    exact dyson_small_ascent_residue_corner_bounds x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl
      k₂ k₁ hBand₂ hBand₁ hOrder hP hN hT hInv hb ha hShiftSwap hCentersSwap
      (S₂ r) (S₁ s) (hUpper₂ r) (hUpper₁ s)
      (by rw [hPhase₂,hR]) (by rw [hPhase₁,hS])
  have hCornerPlain := hCorner (-r₂) r₁ (by rw [neg_sq];exact hCut₂) hCut₁
  have hCornerExp := hCorner r₂ (-r₁) hCut₂ (by rw [neg_sq];exact hCut₁)
  refine ⟨?_,?_,?_,?_⟩
  · exact tendsto_dyson_mixed_opposite_arm_reflected_doublePole_integral x ht hv₁ hv₂ hMass₁ hMass₂
      hP1 hN hT hInv hA hAP hX ha hb hShift.le G hBound hSaddle hGraph
      S₁ S₂ hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hZero₁ hUpper₁ hUpper₂ hPhase₁ hPhase₂
      hRight₁ hLeft₁ hRight₂ hLeft₂ (neg_neg_of_pos hr₂) hr₁ (by rw [neg_sq,hCut₂])
  · simpa only [Lplain,abs_neg] using hCornerPlain.1
  · exact tendsto_dyson_mixed_opposite_arm_reflected_exponential_doublePole_integral x ht hv₁ hv₂ hMass₁ hMass₂
      hP1 hN hT hInv hA hAP hX ha hb hShift.le G hBound hSaddle hGraph
      S₁ S₂ hDiff₁ hDiff₂ hDeriv₁ hDeriv₂ hZero₁ hUpper₁ hUpper₂ hPhase₁ hPhase₂
      hRight₁ hLeft₁ hRight₂ hLeft₂ (neg_neg_of_pos hr₁) hr₂ hCut₂.ge hδ
  · exact (Complex.abs_re_le_norm _).trans hCornerExp.2

end
end AggarwalHuang
