import AggarwalHuang.DysonColoredEndpointLogFarSourceData
import AggarwalHuang.DysonSourceTinyFarEndpointLogIntegral
import AggarwalHuang.PositiveFarStripUnion
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The actual whole descent and far ascent colored endpoint-log kernel -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_colored_endpointLog_whole_descent_far_ascent_integrable_of_source_data {m : ℕ}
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
    (z₀ : ℂ) (D : DysonAscentEndpointLogData P Z z₀) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    ∀ (E : ℝ),E=a ∨ E=b → ∀ e f j : Bool,
      IntegrableOn (dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          (3*10^29:ℝ)*(Real.log P)^5 := by
  intro a b T E hE e f j
  let F := dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) z₀ e f j
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  obtain ⟨hTiny,hBTiny⟩ := dyson_source_tiny_phase_far_endpointLog_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hZEndpoint z₀ D E hE e f j
  obtain ⟨hFar,hBFar⟩ := dyson_colored_endpointLog_far_phase_integrable_of_source_data x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint z₀ D E hE e f j
  obtain ⟨hI,hB⟩ := integrableOn_positive_far_strip_integral_norm_le_of_split hε.le F hTiny hFar hBTiny hBFar
  refine ⟨hI,hB.trans ?_⟩
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hPow : (Real.log P)^4 ≤ (Real.log P)^5 := by
    have h := mul_le_mul_of_nonneg_left hLog (pow_nonneg (zero_le_one.trans hLog) 4)
    simpa only [mul_one,←pow_succ] using h
  nlinarith only [hPow,pow_nonneg (zero_le_one.trans hLog) 5]

theorem dyson_colored_endpointLog_whole_descent_far_ascent_integrable_of_source_endpoint {m : ℕ}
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
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    ∀ (E : ℝ),E=a ∨ E=b → ∀ e f j : Bool,
      IntegrableOn (dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonColoredEndpointLogPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) z₀ e f j p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          (3*10^29:ℝ)*(Real.log P)^5 := by
  let D := dyson_ascent_endpoint_log_data_of_source x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hz₀ hZ₀ Z hZUpper hZPhase hZEndpoint
  exact dyson_colored_endpointLog_whole_descent_far_ascent_integrable_of_source_data x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift W Z
    hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint z₀ D

end
end AggarwalHuang
