import AggarwalHuang.DysonFarGaussianSlice
import AggarwalHuang.DysonSourceTinyFarGaussianSlice
import AggarwalHuang.PositivePhaseIntervalSplit
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The actual whole descent and far ascent colored endpoint-log kernel -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_colored_gaussian_pair_whole_descent_far_slice_integrable_of_source {m : ℕ}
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
    (rFar : ℝ) (hFar : (P^2)⁻¹ < rFar) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ (E : ℝ),E=a ∨ E=b → ∀ e f : Bool,
      IntegrableOn (fun q => dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)) (Ioi (0:ℝ)) volume ∧
      (∫ q in Ioi (0:ℝ),‖dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)‖) ≤
          (10^16:ℝ)*(Real.log P)^3*halfExponentialQuarticPoleWeight rFar := by
  intro a b E hE e f
  let F (q : ℝ) := dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  obtain ⟨hTiny,hBTiny⟩ := dyson_source_tiny_phase_far_gaussian_slice_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hZEndpoint rFar hFar E hE e f
  obtain ⟨hFarI,hBFar⟩ := dyson_colored_gaussian_pair_far_slice_integrable_of_source x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint rFar hFar E hE e f
  obtain ⟨hI,hB⟩ := integrableOn_positive_interval_integral_norm_le_of_split hε.le F hTiny hFarI hBTiny hBFar
  refine ⟨hI,hB.trans ?_⟩
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr
    (by linarith only [hP,Real.exp_one_lt_d9])
  have hC := dysonNearFarLogConstant_bounds (show 2 ≤ P by linarith only [hP])
  have hC0 : 0 ≤ dysonNearFarLogConstant P := by linarith only [hC.1]
  have hSq := pow_le_pow_left₀ hC0 hC.2 2
  have hPow : (Real.log P)^2 ≤ (Real.log P)^3 := by
    have h := mul_le_mul_of_nonneg_left hLog (sq_nonneg (Real.log P))
    simpa only [mul_one,←pow_succ] using h
  have hCoeff : 320*(dysonNearFarLogConstant P)^2+(6*10^15:ℝ)*(Real.log P)^3 ≤
      (10^16:ℝ)*(Real.log P)^3 := by
    nlinarith only [hSq,hPow,pow_nonneg (zero_le_one.trans hLog) 3]
  have hW := halfExponentialQuarticPoleWeight_nonneg (hε.trans hFar).le
  nlinarith only [mul_le_mul_of_nonneg_right hCoeff hW]

end
end AggarwalHuang
