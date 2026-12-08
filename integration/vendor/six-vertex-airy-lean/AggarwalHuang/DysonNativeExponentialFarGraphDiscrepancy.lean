import AggarwalHuang.DysonSourceExponentialFarGraphDiscrepancy
import AggarwalHuang.DysonForeignRadialCutSupport
import AggarwalHuang.RadialFarParameterProductTransfer
import AggarwalHuang.RadialFarVanishingCountTransfer

/-! # The whole descent-graph exponential cut error on either true native far arm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

def dysonNativeExponentialCoreFarGraphKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b : ℝ) (Sa Sb : ℝ → ℂ) (τ : ℝ → ℂ) (f g : Bool) (p : ℝ×ℝ) : ℂ :=
  τ p.1*dysonConjugateIf g (deriv Sa p.1)*dysonConjugateIf f (deriv Sb p.2)*
    dysonExponentialGraphCrossKernel x t a b G (dysonConjugateIf g (Sa p.1)) (dysonConjugateIf f (Sb p.2))

theorem exponentialCoreFarGraphKernel_eq_radialParameterPhase {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b : ℝ) (Sa : ℝ → ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (τ : ℝ → ℂ) (f g : Bool) :
    dysonExponentialCoreFarGraphKernel x G t a b Sa Z s τ f g=
      radialFarParameterPhaseKernel x t b Z s
        (fun u z => τ u*dysonConjugateIf g (deriv Sa u)*
          dysonExponentialGraphCrossKernel x t a b G (dysonConjugateIf g (Sa u)) z) f := by
  funext p
  dsimp only [dysonExponentialCoreFarGraphKernel,radialFarParameterPhaseKernel,radialFarCountPhaseKernel]
  ring

theorem nativeExponentialCoreFarGraphKernel_eq_radialParameterNative {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b : ℝ) (Sa Sb : ℝ → ℂ)
    (τ : ℝ → ℂ) (f g : Bool) :
    dysonNativeExponentialCoreFarGraphKernel x G t a b Sa Sb τ f g=
      radialFarParameterNativeKernel Sb
        (fun u z => τ u*dysonConjugateIf g (deriv Sa u)*
          dysonExponentialGraphCrossKernel x t a b G (dysonConjugateIf g (Sa u)) z) f := by
  funext p
  dsimp only [dysonNativeExponentialCoreFarGraphKernel,radialFarParameterNativeKernel,radialFarCountNativeKernel]
  ring

theorem DysonDescentGraphPhaseData.native_exponential_far_graph_cut_discrepancy_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s,0 < (Sa s).im)
    (hPhaseA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (hZeroB : Sb 0=stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s,0 < (Sb s).im)
    (hPhaseB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ)) (f g left : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb (dysonForeignRadialCutDiscrepancy DB.graph Sa g) f g
    IntegrableOn K (Icc (-ra) ra ×ˢ radialFarArm (10*rb) left) (volume.prod volume) ∧
      (∫ p in Icc (-ra) ra ×ˢ radialFarArm (10*rb) left,‖K p‖ ∂volume.prod volume) ≤
        (2*10^24:ℝ)*(Real.log P)^4 := by
  intro ra rb K
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let sb := stieltjesSpectralPoint u₂ v₂
  let κ := ‖dysonSaddleHessian x u₂ v₂‖
  let R := 10*rb
  let Q := 100*(P^2)⁻¹
  let τ := dysonForeignRadialCutDiscrepancy DB.graph Sa g
  let Z := radialFarArmPhaseBranch Sb hDiffB.continuous κ left
  let H := fun s z => τ s*dysonConjugateIf g (deriv Sa s)*
    dysonExponentialGraphCrossKernel x t a b D.graph (dysonConjugateIf g (Sa s)) z
  have hZ := dyson_radialFarArmPhaseBranch_source_properties x hv₂ Sb hDiffB.continuous hZeroB hUpperB hPhaseB left
  have hP0 : 0 < P := by linarith only [hP]
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨hrb,hScaleB⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < rb at hrb
  change κ*rb^2/2=(P^2)⁻¹ at hScaleB
  have hR : 0 < R := by dsimp only [R];positivity
  have hScale : κ*R^2/2=Q := by dsimp only [R,Q];nlinarith only [hScaleB]
  have hSource := D.exponential_far_outer_cut_discrepancy_graph_full_core_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Z hZ.1 hZ.2.1 hZ.2.2 f g
  have hPI : IntegrableOn (radialFarParameterPhaseKernel x t b Z sb H f)
      (Icc (-ra) ra ×ˢ Ioi Q) (volume.prod volume) := by
    rw [←exponentialCoreFarGraphKernel_eq_radialParameterPhase]
    exact hSource.1
  have hPB : (∫ p in Icc (-ra) ra ×ˢ Ioi Q,‖radialFarParameterPhaseKernel x t b Z sb H f p‖ ∂volume.prod volume) ≤
      (2*10^24:ℝ)*(Real.log P)^4 := by
    rw [←exponentialCoreFarGraphKernel_eq_radialParameterPhase]
    exact hSource.2
  have hTransfer := radial_far_parameter_product_phase_transfer x ht hκ hR hScale b
    (finiteDysonPhase t b x sb) Sb hDiffB hUpperB hPhaseB Z sb left
    (radialFarArmPhaseBranch_agrees Sb hDiffB.continuous hκ hR left sb)
    (Icc (-ra) ra) measurableSet_Icc H f hPI
  have hKernel : K=radialFarParameterNativeKernel Sb H f :=
    nativeExponentialCoreFarGraphKernel_eq_radialParameterNative x D.graph t a b Sa Sb τ f g
  rw [hKernel]
  exact ⟨hTransfer.1,hTransfer.2.le.trans hPB⟩

end
end AggarwalHuang
