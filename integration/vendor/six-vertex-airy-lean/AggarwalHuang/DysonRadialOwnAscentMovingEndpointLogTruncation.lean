import AggarwalHuang.DysonRadialOwnAscentMovingEndpointLogIntegral
import AggarwalHuang.RadialFarTruncationLimit

/-! # Finite radial truncations for the reverse moving endpoint orientation -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_descentGraph_radial_own_ascent_moving_endpoint_log_truncation_tendsto_zero {m : ℕ}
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
    (Se : ℝ → ℂ) (hSe : Continuous Se) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hZero : S 0=stieltjesSpectralPoint u₁ v₁)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ)) (endpointLeft left f : Bool) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let K := fun T => radialMovingEndpointGraphCountKernel x t (dysonGraphEdge t x u₁ v₁) Ga.graph S
      (Se (if endpointLeft then -T else T)) f
    let a := fun T => if left then -T else R
    let b := fun T => if left then -R else T
    (∀ᶠ T in atTop,IntervalIntegrable (K T) volume (a T) (b T)) ∧
    Tendsto (fun T => ∫ r in a T..b T,‖K T r‖) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ r in a T..b T,K T r) atTop (𝓝 0) := by
  intro R K a b
  have hBase := dyson_descentGraph_radial_own_ascent_moving_endpoint_log_integral_tendsto_zero x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga
    Se hSe hSeU hSeP S hDiff hZero hUpper hPhase endpointLeft left f
  exact radial_far_vanishing_mass_on_canonical_truncations K R left hBase.1 hBase.2.1

end
end AggarwalHuang
