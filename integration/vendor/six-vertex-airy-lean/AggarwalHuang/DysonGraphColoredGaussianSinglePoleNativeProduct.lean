import AggarwalHuang.DysonGraphColoredGaussianSinglePoleProduct
import AggarwalHuang.DysonGraphGaussianSinglePoleNativeProduct

namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def dysonGraphColoredGaussianSinglePoleNativeProduct {n : ℕ} (x : Fin n → ℝ)
    (t Egraph Eden : ℝ) (G : VerticalGraph) (S : ℝ → ℂ) (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  let Fnum := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Egraph
  let Fden := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Eden
  dysonConjugateIf e (G.velocity p.1)*
    (dysonConjugateIf f (deriv S p.2)*(Fnum (dysonConjugateIf e (G.path p.1))/Fden (dysonConjugateIf f (S p.2)))/
      (dysonConjugateIf e (G.path p.1)-dysonConjugateIf f (S p.2)))

theorem dyson_graph_gaussian_mixedColor_singlePole_native_product_integrable_of_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₂ v₂ A P B M d : ℝ}
    (ht : 0 < t) (hv₂ : 0 < v₂) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₂ : ℕ)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hb : |dysonGraphEdge t x u₂ v₂| ≤ P) (Egraph : ℝ)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (left : Bool)
    (G : VerticalGraph) (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y)) (hd : 0 < d)
    (hDistance : ∀ r ∈ radialFarArm (dysonResidueRadialCutoff x u₂ v₂ P) left,∀ y,
      d ≤ ‖G.path y-S r‖) :
    let b := dysonGraphEdge t x u₂ v₂
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let μ := (volume : Measure ℝ).prod
      (volume.restrict (radialFarArm (dysonResidueRadialCutoff x u₂ v₂ P) left))
    ∀ e f : Bool,
      Integrable (dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph b G S e f) μ ∧
      (∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph b G S e f p‖ ∂μ) ≤
        (‖F (stieltjesSpectralPoint u₂ v₂)‖⁻¹/d)*
          (∫ y,‖G.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Egraph (G.path y)‖)*(20000000*P^3*Real.log P) := by
  intro b F μ e f
  let κ := ‖dysonSaddleHessian x u₂ v₂‖
  let R := dysonResidueRadialCutoff x u₂ v₂ P
  let Z := radialFarArmPhaseBranch S hDiff.continuous κ left
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hR,hScale⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < R at hR
  have hZ : (∀ q,0 < (Z q).im) ∧
      (∀ q,finiteDysonPhase t b x (Z q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ)) := by
    cases left
    · exact dysonRadialPhaseBranch_properties x hv₂ S hDiff.continuous hUpper hPhase
    · have hNegPhase (r : ℝ) : finiteDysonPhase t b x (S (-r))=
          finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+((κ*r^2/2:ℝ):ℂ) := by
        simpa only [neg_sq] using hPhase (-r)
      exact dysonRadialPhaseBranch_properties x hv₂ (fun r => S (-r))
        (hDiff.continuous.comp continuous_neg) (fun r => hUpper (-r)) hNegPhase
  have hImage : dysonRadialPhaseParameter κ '' radialFarArm R left=Ioi ((P^2)⁻¹) := by
    rw [image_dysonRadialPhaseParameter_far hκ hR,hScale]
  have hZDistance (q : ℝ) (hq : (P^2)⁻¹ < q) (y : ℝ) :
      d ≤ ‖G.path y-positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) q‖ := by
    obtain ⟨r,hr,hqr⟩ := hImage.symm ▸ (show q ∈ Ioi ((P^2)⁻¹) from hq)
    rw [←hqr,radialFarArmPhaseBranch_agrees S hDiff.continuous hκ hR left _ r hr]
    exact hDistance r hr y
  obtain ⟨hI,hBudget⟩ := dyson_graph_gaussian_mixedColor_singlePole_phase_product_integrable_of_source
    x ht hv₂ hMass₂ k₂ hBand₂ hP hN hT hInv hA hAP hX hb Z hZ.1 hZ.2 Egraph
    G hBound hVel hM hReflection hd hZDistance e f
  let H := fun y z => dysonConjugateIf e (G.velocity y)*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Egraph (dysonConjugateIf e (G.path y))/F z)/
    (dysonConjugateIf e (G.path y)-z)
  have hEqPhase : radialFarParameterPhaseKernel x t b Z (stieltjesSpectralPoint u₂ v₂) H f=
      dysonGraphColoredGaussianSinglePolePhaseProduct x t Egraph b b G Z (stieltjesSpectralPoint u₂ v₂) e f := by
    funext p
    dsimp only [radialFarParameterPhaseKernel,radialFarCountPhaseKernel,H,
      dysonGraphColoredGaussianSinglePolePhaseProduct,F]
    ring
  have hEqNative : radialFarParameterNativeKernel S H f=
      dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph b G S e f := by
    funext p
    dsimp only [radialFarParameterNativeKernel,radialFarCountNativeKernel,H,
      dysonGraphColoredGaussianSinglePoleNativeProduct,F]
    ring
  have hMeasure (T : Set ℝ) : (volume : Measure ℝ).prod (volume.restrict T)=
      (volume.prod volume).restrict (univ ×ˢ T) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) univ T)
  have hIP : IntegrableOn (radialFarParameterPhaseKernel x t b Z (stieltjesSpectralPoint u₂ v₂) H f)
      (univ ×ˢ Ioi ((P^2)⁻¹)) (volume.prod volume) := by
    rw [hEqPhase]
    simpa only [IntegrableOn,←hMeasure] using hI
  obtain ⟨hNative,hNorm⟩ := radial_far_parameter_product_phase_transfer x ht hκ hR hScale b
    (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) S hDiff hUpper hPhase Z
    (stieltjesSpectralPoint u₂ v₂) left (radialFarArmPhaseBranch_agrees S hDiff.continuous hκ hR left _)
    univ MeasurableSet.univ H f hIP
  rw [hEqNative] at hNative hNorm
  rw [hEqPhase] at hNorm
  constructor
  · simpa only [μ,IntegrableOn,←hMeasure,R] using hNative
  · have hNativeEq : (∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph b G S e f p‖ ∂μ)=
        (∫ p,‖dysonGraphColoredGaussianSinglePolePhaseProduct x t Egraph b b G Z (stieltjesSpectralPoint u₂ v₂) e f p‖
          ∂(volume : Measure ℝ).prod (volume.restrict (Ioi ((P^2)⁻¹)))) := by
      simpa only [μ,←hMeasure,R] using hNorm
    exact hNativeEq.trans_le hBudget

end
end AggarwalHuang
