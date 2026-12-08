import AggarwalHuang.DysonNativeExponentialFiniteCutDiscrepancy

/-! # Finite native source bounds for the original scaled cut discrepancies -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonDescentGraphPhaseData.scaled_native_own_core_cut_discrepancy_finite_far_integrable_bound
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
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ)) (T : ℝ) (first left f g : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := dysonScaledNativeOwnCoreCutDiscrepancy x D.graph DB.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb first f g
    let μ := (volume : Measure ℝ).restrict (Ioc (-ra) ra)
    let ν := (volume : Measure ℝ).restrict (dysonFiniteRadialFarInterval rb T left)
    (Integrable K (μ.prod ν) ∧ (∫ p,‖K p‖ ∂μ.prod ν) ≤ (10^25:ℝ)*(Real.log P)^4) ∧
      (Integrable (fun p : ℝ×ℝ => K (p.2,p.1)) (ν.prod μ) ∧
        (∫ p,‖K (p.2,p.1)‖ ∂ν.prod μ) ≤ (10^25:ℝ)*(Real.log P)^4) := by
  intro ra rb K μ ν
  have hFull := D.scaled_native_own_core_cut_discrepancy_full_far_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Sb hDiffB hZeroB hUpperB hPhaseB first f g
  exact finite_radial_far_product_restrict_and_swap ra rb T ((10^25:ℝ)*(Real.log P)^4) left K hFull.1 hFull.2

end
end AggarwalHuang
