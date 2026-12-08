import AggarwalHuang.DysonTinyPhaseFarGaussianSlice
import AggarwalHuang.DysonSteepDirectionComponents
import AggarwalHuang.DysonResidueRadialCutoff

/-! # Actual source data construct the tiny-descent far-ascent Gaussian strip -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem dyson_source_tiny_phase_far_gaussian_slice_integrable_integral_norm_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ A P : ℝ}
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
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (rFar : ℝ) (hFar : (P^2)⁻¹ < rFar) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ E : ℝ,E=a ∨ E=b → ∀ e f : Bool,
      IntegrableOn (fun q => dysonColoredGaussianPairPhaseKernel x t a b E W Z
        (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f (q,rFar))
        (Ioo 0 ((P^2)⁻¹)) volume ∧
      (∫ q in Ioo 0 ((P^2)⁻¹),‖dysonColoredGaussianPairPhaseKernel x t a b E W Z
        (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)‖) ≤
          320*(dysonNearFarLogConstant P)^2*halfExponentialQuarticPoleWeight rFar := by
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₁ hMass₁
  obtain ⟨d,_,hd,_,hDirection,-,-,-,-⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u₁ v₁) (dysonSaddleHessian_re_pos x u₁ hv₁)
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁
    (show 0 < P by linarith only [hP])
  exact dyson_tiny_phase_far_gaussian_slice_integrable_integral_norm_le x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget hd hDirection hr hScale
    W Z hWUpper hZUpper hWPhase hZPhase hZEndpoint rFar hFar

end
end AggarwalHuang
