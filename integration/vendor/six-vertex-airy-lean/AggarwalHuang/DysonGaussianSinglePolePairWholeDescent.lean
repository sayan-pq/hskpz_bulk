import AggarwalHuang.DysonGaussianSinglePolePairFarIntegral
import AggarwalHuang.DysonSourceTinyFarGaussianSinglePoleIntegral
import AggarwalHuang.PositiveFarStripUnion
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The actual whole descent and far ascent colored endpoint-log kernel -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

def dysonGaussianSinglePolePairIntegralBudget {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (a b A P : ℝ) : ℝ :=
  (10^25:ℝ)*(2*dysonMixedSourceRadius x ht a b A+2)*(Real.log P)^4+
    (10^12:ℝ)*(Real.log P)^2*
      (72000000*dysonMixedSourceRadius x ht a b A*(Real.log P)^2+3000000000*Real.log P)


theorem dyson_colored_gaussian_singlePole_pair_whole_descent_far_ascent_integrable_of_source {m : ℕ}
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
    :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let T := Ioi (0:ℝ) ×ˢ Ioi ((P^2)⁻¹)
    ∀ (E : ℝ),E=a ∨ E=b → ∀ e f : Bool,
      IntegrableOn (dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f) T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f p‖ ∂((volume : Measure ℝ).prod volume)) ≤
          dysonGaussianSinglePolePairIntegralBudget x ht a b A P := by
  intro a b T E hE e f
  let F := dysonColoredGaussianSinglePolePairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) e f
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  obtain ⟨hTiny,hBTiny⟩ := dyson_source_tiny_phase_far_gaussian_singlePole_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hZEndpoint E hE e f
  obtain ⟨hFar,hBFar⟩ := dyson_colored_gaussian_singlePole_pair_far_phase_integrable_of_source x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint E hE e f
  obtain ⟨hI,hB⟩ := integrableOn_positive_far_strip_integral_norm_le_of_split hε.le F hTiny hFar hBTiny hBFar
  exact ⟨hI,hB⟩

end
end AggarwalHuang
