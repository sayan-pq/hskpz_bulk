import AggarwalHuang.DysonGraphInnerRemoteEndpointLogLimit
import AggarwalHuang.RadialFarVanishingCountTransfer
import AggarwalHuang.DysonResidueRadialCutoff
import AggarwalHuang.DysonRadialEndpointPolynomialGrowth

/-! # Actual whole-Ga inner remote logs on the genuine native outer radial arms -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def dysonGraphInnerRemoteLogTransform {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (G : VerticalGraph) (remote z : ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  (F z)⁻¹ * (∫ y,G.velocity y*(F (G.path y)/(G.path y-z)^2*
    (Complex.log (G.path y-remote)-Complex.log (G.path y-conj remote))))

def radialGraphInnerRemoteLogKernel {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (G : VerticalGraph) (S : ℝ → ℂ) (remote : ℂ) (f : Bool) (r : ℝ) : ℂ :=
  radialFarCountNativeKernel S (dysonGraphInnerRemoteLogTransform x t E G remote) f r

theorem DysonDescentGraphPhaseData.native_inner_remote_endpoint_log_tendsto_zero_of_real_height_ends {m : ℕ}
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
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
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (left : Bool)
    (R : α → ℂ) (hRReal : Tendsto (fun q => |(R q).re|) l atTop)
    (hRHeight : Tendsto (fun q => (R q).im) l (𝓝 0))
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (f : Bool) :
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := fun q => radialGraphInnerRemoteLogKernel x t E D.graph S (R q) f
    (∀ᶠ q in l,IntegrableOn (K q) (radialFarArm rb left) volume) ∧
    Tendsto (fun q => ∫ r in radialFarArm rb left,‖K q r‖) l (𝓝 0) ∧
    Tendsto (fun q => ∫ r in radialFarArm rb left,K q r) l (𝓝 0) := by
  intro rb K
  let b := dysonGraphEdge t x u₂ v₂
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let κ := ‖dysonSaddleHessian x u₂ v₂‖
  let V := radialFarArmPhaseBranch S hDiff.continuous κ left
  have hV := dyson_radialFarArmPhaseBranch_source_properties x hv₂ S hDiff.continuous hZero hUpper hPhase left
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hrb,hScale⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < rb at hrb
  have hData := D.graph_inner_remote_endpoint_log_tendsto_zero_of_real_height_ends
    ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    V hV.1 hV.2.1 hV.2.2 R hRReal hRHeight E hE f
  let H := fun q => dysonGraphInnerRemoteLogTransform x t E D.graph (R q)
  have hEq (q : α) : radialFarCountPhaseKernel x t b V s₂ (H q) f=
      dysonGraphInnerRemoteLogPhaseKernel x t b E D.graph V s₂ (R q) f := by
    funext r
    dsimp only [radialFarCountPhaseKernel,H,dysonGraphInnerRemoteLogTransform,
      dysonGraphInnerRemoteLogPhaseKernel]
    ring
  have hI : ∀ᶠ q in l,IntegrableOn (radialFarCountPhaseKernel x t b V s₂ (H q) f)
      (Ioi ((P^2)⁻¹)) volume := by
    simpa only [hEq] using hData.1
  have hMass : Tendsto (fun q => ∫ r in Ioi ((P^2)⁻¹),
      ‖radialFarCountPhaseKernel x t b V s₂ (H q) f r‖) l (𝓝 0) := by
    simpa only [hEq] using hData.2.1
  exact radial_far_count_phase_vanishing_transfer x ht hκ hrb hScale b
    (finiteDysonPhase t b x s₂) S hDiff hUpper hPhase V s₂ left
    (radialFarArmPhaseBranch_agrees S hDiff.continuous hκ hrb left s₂) H f hI hMass

theorem DysonDescentGraphPhaseData.native_inner_remote_radial_endpoint_log_tendsto_zero {m : ℕ}
    {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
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
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (left : Bool)
    {uR vR : ℝ} (hvR : 0 < vR) (SR : ℝ → ℂ) (hSR : Continuous SR)
    (hSRUpper : ∀ r,0 < (SR r).im)
    (hSRPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x uR vR) x (SR r)=
      finiteDysonPhase t (dysonGraphEdge t x uR vR) x (stieltjesSpectralPoint uR vR)+
        ((‖dysonSaddleHessian x uR vR‖*r^2/2:ℝ):ℂ)) (endpointLeft : Bool)
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (f : Bool) :
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := fun T => radialGraphInnerRemoteLogKernel x t E D.graph S (SR (if endpointLeft then -T else T)) f
    (∀ᶠ T in atTop,IntegrableOn (K T) (radialFarArm rb left) volume) ∧
    Tendsto (fun T => ∫ r in radialFarArm rb left,‖K T r‖) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ r in radialFarArm rb left,K T r) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hReal,hHeight,_hRate⟩ := dyson_radial_endpoint_real_growth_controls_parameter
    x ht hvR A hX SR hSR hSRUpper hSRPhase endpointLeft
  exact D.native_inner_remote_endpoint_log_tendsto_zero_of_real_height_ends
    ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    S hDiff hZero hUpper hPhase left (fun T => SR (if endpointLeft then -T else T)) hReal hHeight E hE f

end
end AggarwalHuang
