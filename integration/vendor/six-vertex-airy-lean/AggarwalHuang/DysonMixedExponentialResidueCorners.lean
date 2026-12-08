import AggarwalHuang.CurveExponentialDoublePole
import AggarwalHuang.DysonMixedAscentTailCuts

/-!
# Actual opposite ascent tails satisfy the exponential corner formula

The mixed phase gap supplies every slit-plane condition from genuine
Dyson graph cuts. The result is a finite exact identity, with no
remaining avoidance or integrability premise.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

theorem dyson_mixed_exponential_residue_finite_corners {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P B : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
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
    {aL bR : ℝ} (haL : aL < 0) (hbR : 0 < bR)
    (hCut : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*bR^2/2)
    {δ R : ℝ} (hδ : 0 < δ) (hRLeft : -R ≤ aL) (hRRight : bR ≤ R) :
    let γ := c1DysonContourArc S₂ hDiff₂ hDeriv₂ bR R
    let η := c1DysonContourArc S₁ hDiff₁ hDeriv₁ (-R) aL
    γ.integral (fun z => η.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))-
      γ.integral (fun z => η.conjugate.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2)) =
      curveExponentialPrimitiveReflectionDifference δ (S₂ R) (S₁ (-R))-
        curveExponentialPrimitiveReflectionDifference δ (S₂ R) (S₁ aL)-
        curveExponentialPrimitiveReflectionDifference δ (S₂ bR) (S₁ (-R))+
        curveExponentialPrimitiveReflectionDifference δ (S₂ bR) (S₁ aL) := by
  have hRight (r : ℝ) (hr : bR ≤ r) : (G.path (S₂ r).im).re < (S₂ r).re := by
    have hrPos : 0 < r := hbR.trans_le hr
    have hSquare : bR^2 ≤ r^2 := (sq_le_sq₀ hbR.le hrPos.le).mpr hr
    have hCutR : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*r^2/2 :=
      hCut.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare (norm_nonneg _)) (by norm_num))
    exact (dyson_mixed_radial_graph_rightCut_iff_pos_of_phase_cutoff x ht hv₁ hv₂ hMass₁ hMass₂
      hP hN hT hInv hA hAP hX ha hb hShift G hBound hGraph S₂ hDiff₂.continuous hUpper₂
      hPhase₂ hRight₂ hLeft₂ hCutR).mpr hrPos
  have hLeft (s : ℝ) (hs : s ≤ aL) : (S₁ s).re ≤ (G.path (S₁ s).im).re := by
    apply le_of_not_gt
    intro hBad
    have hSelf := (dyson_radial_ascent_graph_rightCut_iff_pos x hv₁ G hBound hSaddle
      (fun y hy => (hGraph y hy).2) S₁ hDiff₁.continuous hZero₁ hUpper₁ hPhase₁ hRight₁ hLeft₁ s).mp hBad
    exact (hs.trans_lt haL).not_gt hSelf
  exact (c1DysonContourArc S₂ hDiff₂ hDeriv₂ bR R).reflected_exponential_doublePole_difference_of_graph_cuts
    hRRight hRLeft (c1DysonContourArc S₁ hDiff₁ hDeriv₁ (-R) aL) hδ G
    (fun r _ => hUpper₂ r) (fun s _ => hUpper₁ s)
    (fun r hr => hRight r hr.1) (fun s hs => hLeft s hs.2)

end
end AggarwalHuang
