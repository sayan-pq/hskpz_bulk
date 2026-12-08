import AggarwalHuang.DysonAscentEndpointLogData
import AggarwalHuang.RadialFarVanishingCountTransfer
import AggarwalHuang.DysonResidueRadialCutoff

/-! # Actual intrinsic radial cutoffs supply colored endpoint-log data -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

noncomputable def dyson_radial_cutoff_endpoint_log_data_of_source {m : ℕ}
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
    (Se S : ℝ → ℂ) (hSeU : ∀ r,0 < (Se r).im)
    (hSeP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Se r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (endpointLeft left : Bool) :
    DysonAscentEndpointLogData P (radialFarArmPhaseBranch S hS ‖dysonSaddleHessian x u₂ v₂‖ left)
      (Se (if endpointLeft then -dysonResidueRadialCutoff x u₁ v₁ P else dysonResidueRadialCutoff x u₁ v₁ P)) := by
  let r := dysonResidueRadialCutoff x u₁ v₁ P
  have hP0 : 0 < P := by linarith only [hP]
  have hScale := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).2
  have hAt : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Se (if endpointLeft then -r else r))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ) := by
    rw [hSeP]
    congr 2
    cases endpointLeft <;> simpa only [Bool.false_eq_true,if_false,if_true,neg_sq] using hScale
  have hV := dyson_radialFarArmPhaseBranch_source_properties x hv₂ S hS hZero hUpper hPhase left
  exact dyson_ascent_endpoint_log_data_of_source x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift (hSeU _) hAt
    (radialFarArmPhaseBranch S hS ‖dysonSaddleHessian x u₂ v₂‖ left) hV.1 hV.2.1 hV.2.2

end
end AggarwalHuang
