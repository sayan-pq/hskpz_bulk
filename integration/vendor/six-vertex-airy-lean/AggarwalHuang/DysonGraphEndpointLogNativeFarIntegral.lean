import AggarwalHuang.DysonConstructedGraphEndpointLogFarIntegral
import AggarwalHuang.RadialFarEndpointLogTransfer
import AggarwalHuang.DysonResidueRadialCutoff

/-! # Actual native far arms inherit the source graph-count endpoint-log budget -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_descentGraph_endpointLog_native_far_integrable_of_source_data {m : ℕ}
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

    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (left : Bool) (z₀ : ℂ) :
    let κ := ‖dysonSaddleHessian x u₂ v₂‖
    let Z := radialFarArmPhaseBranch S hDiff.continuous κ left
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    DysonAscentEndpointLogData P Z z₀ →
    ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ → ∀ f j : Bool,
      IntegrableOn (radialFarEndpointLogNativeKernel S (dysonGraphCountIntegrand x t E Ga.graph) z₀ f j)
        (radialFarArm R left) volume ∧
      (∫ r in radialFarArm R left,‖radialFarEndpointLogNativeKernel S
        (dysonGraphCountIntegrand x t E Ga.graph) z₀ f j r‖) ≤ (12*10^29:ℝ)*(Real.log P)^5 := by
  intro κ Z R D E hE f j
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hR,hScale⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < R at hR
  have hZ : (∀ q,0 < (Z q).im) ∧
      (∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ)) := by
    cases left
    · exact dysonRadialPhaseBranch_properties x hv₂ S hDiff.continuous hUpper hPhase
    · have hNegPhase (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S (-r))=
          finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
            ((κ*r^2/2:ℝ):ℂ) := by simpa only [neg_sq] using hPhase (-r)
      exact dysonRadialPhaseBranch_properties x hv₂ (fun r => S (-r))
        (hDiff.continuous.comp continuous_neg) (fun r => hUpper (-r)) hNegPhase
  have hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)) := by
    cases left
    · simpa only [Z, radialFarArmPhaseBranch, Bool.false_eq_true, ite_false, hZero] using dysonRadialPhaseBranch_endpoint S hDiff.continuous κ
    · simpa only [Z, radialFarArmPhaseBranch, Bool.true_eq, ite_true, neg_zero, hZero] using dysonRadialPhaseBranch_endpoint (fun r => S (-r))
        (hDiff.continuous.comp continuous_neg) κ
  obtain ⟨hI,hB⟩ := dyson_descentGraphPhaseData_endpointLog_far_integrable_of_source_data x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga Z
    hZ.1 hZ.2 hZE z₀ D E hE f j
  exact radial_far_endpointLog_phase_integrable_integral_norm_le x ht hκ hR hScale
    (dysonGraphEdge t x u₂ v₂) (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂))
    S hDiff hUpper hPhase Z (stieltjesSpectralPoint u₂ v₂) left
    (radialFarArmPhaseBranch_agrees S hDiff.continuous hκ hR left (stieltjesSpectralPoint u₂ v₂))
    (dysonGraphCountIntegrand x t E Ga.graph) z₀ f j hI hB

theorem dyson_descentGraph_endpointLog_native_far_integrable_of_source_endpoint {m : ℕ}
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

    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (z₀ : ℂ) (hz₀ : 0 < z₀.im)
    (hZ₀ : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) :
    ∀ left : Bool,∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ → ∀ f j : Bool,
      IntegrableOn (radialFarEndpointLogNativeKernel S (dysonGraphCountIntegrand x t E Ga.graph) z₀ f j)
        (radialFarArm (dysonResidueRadialCutoff x u₂ v₂ P) left) volume ∧
      (∫ r in radialFarArm (dysonResidueRadialCutoff x u₂ v₂ P) left,
        ‖radialFarEndpointLogNativeKernel S (dysonGraphCountIntegrand x t E Ga.graph) z₀ f j r‖) ≤
          (12*10^29:ℝ)*(Real.log P)^5 := by
  intro left
  let κ := ‖dysonSaddleHessian x u₂ v₂‖
  let Z := radialFarArmPhaseBranch S hDiff.continuous κ left
  have hZ : (∀ q,0 < (Z q).im) ∧
      (∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ)) := by
    cases left
    · exact dysonRadialPhaseBranch_properties x hv₂ S hDiff.continuous hUpper hPhase
    · have hNegPhase (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S (-r))=
          finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
            ((κ*r^2/2:ℝ):ℂ) := by simpa only [neg_sq] using hPhase (-r)
      exact dysonRadialPhaseBranch_properties x hv₂ (fun r => S (-r))
        (hDiff.continuous.comp continuous_neg) (fun r => hUpper (-r)) hNegPhase
  have hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)) := by
    cases left
    · simpa only [Z, radialFarArmPhaseBranch, Bool.false_eq_true, ite_false, hZero] using dysonRadialPhaseBranch_endpoint S hDiff.continuous κ
    · simpa only [Z, radialFarArmPhaseBranch, Bool.true_eq, ite_true, neg_zero, hZero] using dysonRadialPhaseBranch_endpoint (fun r => S (-r))
        (hDiff.continuous.comp continuous_neg) κ
  let D := dyson_ascent_endpoint_log_data_of_source x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hz₀ hZ₀ Z hZ.1 hZ.2 hZE
  exact dyson_descentGraph_endpointLog_native_far_integrable_of_source_data x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga S hDiff hZero hUpper hPhase left z₀ D

end
end AggarwalHuang
