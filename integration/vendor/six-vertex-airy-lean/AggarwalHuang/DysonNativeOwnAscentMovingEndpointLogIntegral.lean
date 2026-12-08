import AggarwalHuang.DysonGraphOwnAscentMovingEndpointLogIntegral
import AggarwalHuang.DysonNativeMovingEndpointLogIntegral
import AggarwalHuang.RadialFarVanishingCountTransfer

/-! # The reverse endpoint orientation on the original Gaussian graph's own radial arm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_descentGraph_native_own_ascent_moving_endpoint_log_integral_tendsto_zero {m : ℕ}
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
    (Ga : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ q,0 < (Z q).im)
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hZero : S 0=stieltjesSpectralPoint u₁ v₁)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ)) (left f : Bool) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let K := fun q => radialMovingEndpointGraphCountKernel x t (dysonGraphEdge t x u₁ v₁) Ga.graph S (Z q) f
    (∀ᶠ q in atTop,IntegrableOn (K q) (radialFarArm R left) volume) ∧
    Tendsto (fun q => ∫ r in radialFarArm R left,‖K q r‖) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ r in radialFarArm R left,K q r) atTop (𝓝 0) := by
  intro R K
  let a := dysonGraphEdge t x u₁ v₁
  let s := stieltjesSpectralPoint u₁ v₁
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let V := radialFarArmPhaseBranch S hDiff.continuous κ left
  have hV := dyson_radialFarArmPhaseBranch_source_properties x hv₁ S hDiff.continuous hZero hUpper hPhase left
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hR,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < R at hR
  have hData := dyson_descentGraph_own_ascent_moving_endpoint_log_integral_tendsto_zero x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga Z V
    hZU hV.1 hZP hV.2.1 hV.2.2 f
  let H := fun q : Ioi (0:ℝ) => fun z : ℂ => dysonGraphCountIntegrand x t a Ga.graph z*
    (Complex.log (z-Z q)-Complex.log (z-conj (Z q)))
  have hI : ∀ᶠ q in atTop,IntegrableOn (radialFarCountPhaseKernel x t a V s (H q) f)
      (Ioi ((P^2)⁻¹)) volume := hData.1.mono fun q hq => by
    simpa only [radialFarCountPhaseKernel,H,dysonGraphCountPhaseKernel,mul_assoc] using hq
  have hMass : Tendsto (fun q => ∫ r in Ioi ((P^2)⁻¹),
      ‖radialFarCountPhaseKernel x t a V s (H q) f r‖) atTop (𝓝 0) := by
    simpa only [radialFarCountPhaseKernel,H,dysonGraphCountPhaseKernel,mul_assoc] using hData.2.1
  have hNative := radial_far_count_phase_vanishing_transfer x ht hκ hR hScale a
    (finiteDysonPhase t a x s) S hDiff hUpper hPhase V s left
    (radialFarArmPhaseBranch_agrees S hDiff.continuous hκ hR left s) H f hI hMass
  have hKernel (q : Ioi (0:ℝ)) : radialFarCountNativeKernel S (H q) f=K q := by
    funext r
    dsimp only [K,radialMovingEndpointGraphCountKernel,radialGraphCountKernel,
      radialFarCountNativeKernel,H,a]
    ring
  simpa only [hKernel] using hNative

end
end AggarwalHuang
