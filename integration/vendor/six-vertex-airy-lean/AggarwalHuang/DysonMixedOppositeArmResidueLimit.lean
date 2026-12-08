import AggarwalHuang.CurveDoublePoleOppositeArmLimit
import AggarwalHuang.DysonMixedAscentTailCuts
import AggarwalHuang.DysonPhaseAscentHeight

/-!
# The undamped opposite-arm Dyson residue has an exact signed limit

Tail-cut agreement supplies actual pole avoidance. The genuine phase
and real ends supply the height-zero boundary limits. The remaining
quantity is the logarithmic ratio at the two finite core endpoints.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

theorem tendsto_dyson_mixed_opposite_arm_reflected_doublePole_integral {m : ℕ}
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
    (hCut : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*aL^2/2) :
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc S₂ hDiff₂ hDeriv₂ (-R) aL
      let δ := c1DysonContourArc S₁ hDiff₁ hDeriv₁ bR R
      (γ.integral (fun z => δ.integral (fun w => (z-w)⁻¹^2))-
        γ.integral (fun z => δ.conjugate.integral (fun w => (z-w)⁻¹^2))).re)
      atTop (𝓝 (-curveLogDistanceRatio (S₂ aL) (S₁ bR))) := by
  have hNo (r : ℝ) (hr : r ≤ aL) (s : ℝ) (hs : bR ≤ s) : S₂ r ≠ S₁ s := by
    have hrNeg : r < 0 := hr.trans_lt haL
    have hsPos : 0 < s := hbR.trans_le hs
    have hSquare : aL^2 ≤ r^2 := by
      have h := (sq_le_sq₀ (neg_nonneg.mpr haL.le) (neg_nonneg.mpr hrNeg.le)).mpr (neg_le_neg hr)
      simpa only [neg_sq] using h
    have hCutR : (P^2)⁻¹ ≤ ‖dysonSaddleHessian x u₂ v₂‖*r^2/2 :=
      hCut.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare (norm_nonneg _)) (by norm_num))
    have hMixed := dyson_mixed_radial_graph_rightCut_iff_pos_of_phase_cutoff x ht hv₁ hv₂ hMass₁ hMass₂
      hP hN hT hInv hA hAP hX ha hb hShift G hBound hGraph S₂ hDiff₂.continuous hUpper₂
      hPhase₂ hRight₂ hLeft₂ hCutR
    have hSelf := (dyson_radial_ascent_graph_rightCut_iff_pos x hv₁ G hBound hSaddle
      (fun y hy => (hGraph y hy).2) S₁ hDiff₁.continuous hZero₁ hUpper₁ hPhase₁ hRight₁ hLeft₁ s).mpr hsPos
    intro hEq
    rw [←hEq] at hSelf
    exact hrNeg.not_gt (hMixed.mp hSelf)
  have hIm₁ := tendsto_im_zero_of_phase_im_fixed_and_re_atTop x ht (dysonGraphEdge t x u₁ v₁)
    (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im S₁
    (Eventually.of_forall fun r => (hUpper₁ r).le)
    (Eventually.of_forall fun r => by rw [hPhase₁]; simp only [Complex.add_im,Complex.ofReal_im,add_zero]) hRight₁
  have hIm₂ := tendsto_im_zero_of_phase_im_fixed_and_re_atBot x ht (dysonGraphEdge t x u₂ v₂)
    (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im S₂
    (Eventually.of_forall fun r => (hUpper₂ r).le)
    (Eventually.of_forall fun r => by rw [hPhase₂]; simp only [Complex.add_im,Complex.ofReal_im,add_zero]) hLeft₂
  exact tendsto_opposite_arm_reflected_doublePole_integral S₂ S₁ hDiff₂ hDiff₁ hDeriv₂ hDeriv₁
    hUpper₂ hUpper₁ hLeft₂ hRight₁ hIm₂ hIm₁ aL bR hNo

end
end AggarwalHuang
