import AggarwalHuang.DysonColoredEndpointLogPhaseKernel
import AggarwalHuang.DysonAscentEndpointLogGeometry

/-! # Actual neighboring-cut endpoint logarithms in both original Gaussian colors -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_colored_endpointLog_phase_point_bound {m : ℕ}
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
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let c := (finiteDysonPhase t b x z₀-dysonCriticalPhase x ht b).re
    ((P^2)⁻¹/2 ≤ c ∧ c ≤ 2*(P^2)⁻¹ ∧ 0 < c ∧ c ≤ 1) ∧
    ∀ (q r : Ioi (0:ℝ)),(P^2)⁻¹ ≤ q.val+r.val → r.val ≠ c → ∀ e f j : Bool,
      ‖dysonColoredEndpointLogPhaseKernel x t a b a W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j (q.val,r.val)‖ ≤
          2000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
            halfExponentialQuarticPoleWeight r.val*(dysonNearFarLogConstant P+11*r.val+|Real.log (|r.val-c|)|) ∧
      ‖dysonColoredEndpointLogPhaseKernel x t a b b W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j (q.val,r.val)‖ ≤
          2000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
            halfExponentialQuarticPoleWeight r.val*(dysonNearFarLogConstant P+11*r.val+|Real.log (|r.val-c|)|) := by
  intro a b c
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hGeo := dyson_ascent_neighbor_endpoint_log_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hz₀ hZ₀ Z hZUpper hZPhase hZEndpoint
  refine ⟨hGeo.1,?_⟩
  intro q r hCut hOff e f j
  have hLog := norm_complex_log_signed_sub_le_shifted_majorant
    (dysonNearFarLogConstant_bounds hP2).1 r.prop.le (hGeo.2 r hOff).1 (hGeo.2 r hOff).2 f j
  have hPair := dyson_mixed_steep_reflected_gaussian_pole_pair_point_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP2 hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper hWPhase hZPhase
      hWEndpoint hZEndpoint q r hCut e f
  let K (E : ℝ) := dysonConjugateIf e ((deriv (finiteDysonPhase t a x) (W q))⁻¹)*
    dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (Z r))⁻¹)*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e (W q))/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f (Z r)))/
      (dysonConjugateIf e (W q)-dysonConjugateIf f (Z r))^2
  have hBound (E : ℝ) (hK : ‖K E‖ ≤ 1000000000000*(Real.log P)^2*
      halfExponentialQuarticPoleWeight q.val*halfExponentialQuarticPoleWeight r.val) :
      ‖dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j (q.val,r.val)‖ ≤
          2000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
            halfExponentialQuarticPoleWeight r.val*(dysonNearFarLogConstant P+11*r.val+|Real.log (|r.val-c|)|) := by
    have hWeightQ := halfExponentialQuarticPoleWeight_nonneg q.prop.le
    have hWeightR := halfExponentialQuarticPoleWeight_nonneg r.prop.le
    have h := mul_le_mul hK hLog (norm_nonneg _)
      (by positivity : 0 ≤ 1000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight q.val*
        halfExponentialQuarticPoleWeight r.val)
    dsimp only [dysonColoredEndpointLogPhaseKernel]
    rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop,norm_mul]
    exact h.trans_eq (by ring)
  exact ⟨hBound a hPair.1,hBound b hPair.2⟩

end
end AggarwalHuang
