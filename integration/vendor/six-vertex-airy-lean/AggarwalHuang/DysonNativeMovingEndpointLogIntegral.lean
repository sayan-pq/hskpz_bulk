import AggarwalHuang.DysonGraphMovingEndpointLogIntegral
import AggarwalHuang.RadialFarCountTransfer
import AggarwalHuang.DysonResidueRadialCutoff

/-! # Vanishing remote endpoint logarithms on both genuine native radial arms -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def radialMovingEndpointGraphCountKernel {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (G : VerticalGraph) (S : ℝ → ℂ) (z : ℂ) (f : Bool) (r : ℝ) : ℂ :=
  radialGraphCountKernel x t E G S f r*
    (Complex.log (dysonConjugateIf f (S r)-z)-
      Complex.log (dysonConjugateIf f (S r)-conj z))

theorem dyson_descentGraph_native_moving_endpoint_log_integral_tendsto_zero {m : ℕ}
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
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (left : Bool)
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (f : Bool) :
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    let K := fun q => radialMovingEndpointGraphCountKernel x t E Ga.graph S (Z q) f
    (∀ᶠ q in atTop,IntegrableOn (K q) (radialFarArm R left) volume) ∧
    Tendsto (fun q => ∫ r in radialFarArm R left,‖K q r‖) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ r in radialFarArm R left,K q r) atTop (𝓝 0) := by
  intro R K
  let κ := ‖dysonSaddleHessian x u₂ v₂‖
  let V := radialFarArmPhaseBranch S hDiff.continuous κ left
  let s := stieltjesSpectralPoint u₂ v₂
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hR,hScale⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < R at hR
  have hV : (∀ q,0 < (V q).im) ∧
      (∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (V q)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s+(q.val:ℂ)) := by
    cases left
    · exact dysonRadialPhaseBranch_properties x hv₂ S hDiff.continuous hUpper hPhase
    · have hNegPhase (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S (-r))=
          finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s+((κ*r^2/2:ℝ):ℂ) := by
        simpa only [neg_sq] using hPhase (-r)
      exact dysonRadialPhaseBranch_properties x hv₂ (fun r => S (-r))
        (hDiff.continuous.comp continuous_neg) (fun r => hUpper (-r)) hNegPhase
  have hVE : Tendsto V (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) := by
    cases left
    · simpa only [hZero] using dysonRadialPhaseBranch_endpoint S hDiff.continuous κ
    · simpa only [neg_zero,hZero] using dysonRadialPhaseBranch_endpoint (fun r => S (-r))
        (hDiff.continuous.comp continuous_neg) κ
  have hData := dyson_descentGraph_moving_endpoint_log_integral_tendsto_zero x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga Z V
    hZU hV.1 hZP hV.2 hVE E hE f
  let H := fun q : Ioi (0:ℝ) => fun z : ℂ => dysonGraphCountIntegrand x t E Ga.graph z*
    (Complex.log (z-Z q)-Complex.log (z-conj (Z q)))
  have hTransfer : ∀ᶠ q in atTop,
      IntegrableOn (K q) (radialFarArm R left) volume ∧
      (∫ r in radialFarArm R left,‖K q r‖)=
        ∫ r in Ioi ((P^2)⁻¹),‖dysonGraphCountPhaseKernel x t (dysonGraphEdge t x u₂ v₂) E
          Ga.graph V s f r*(Complex.log (dysonConjugateIf f (positiveCurveExtension V s r)-Z q)-
            Complex.log (dysonConjugateIf f (positiveCurveExtension V s r)-conj (Z q)))‖ := by
    filter_upwards [hData.1] with q hq
    have hI : IntegrableOn (radialFarCountPhaseKernel x t (dysonGraphEdge t x u₂ v₂) V s (H q) f)
        (Ioi ((P^2)⁻¹)) volume := by
      simpa only [radialFarCountPhaseKernel,H,dysonGraphCountPhaseKernel,mul_assoc] using hq
    have h := radial_far_count_phase_transfer x ht hκ hR hScale (dysonGraphEdge t x u₂ v₂)
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s) S hDiff hUpper hPhase V s left
      (radialFarArmPhaseBranch_agrees S hDiff.continuous hκ hR left s) (H q) f hI
    have hKernel : radialFarCountNativeKernel S (H q) f=K q := by
      funext r
      dsimp only [K,radialMovingEndpointGraphCountKernel,radialGraphCountKernel,
        radialFarCountNativeKernel,H]
      ring
    rw [hKernel] at h
    simpa only [K,radialMovingEndpointGraphCountKernel,radialGraphCountKernel,
      radialFarCountNativeKernel,radialFarCountPhaseKernel,H,dysonGraphCountPhaseKernel,mul_assoc] using h
  have hMass : Tendsto (fun q => ∫ r in radialFarArm R left,‖K q r‖) atTop (𝓝 0) := by
    apply hData.2.1.congr'
    filter_upwards [hTransfer] with q hq
    exact hq.2.symm
  exact ⟨hTransfer.mono fun _ h => h.1,hMass,squeeze_zero_norm'
    (Eventually.of_forall fun q => norm_integral_le_integral_norm (K q)) hMass⟩

end
end AggarwalHuang
