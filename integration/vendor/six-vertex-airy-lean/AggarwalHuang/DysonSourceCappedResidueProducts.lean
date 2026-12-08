import AggarwalHuang.DysonSourceRealCappedFarArcs
import AggarwalHuang.DysonSelectedRealCappedResidueProduct

/-! # Source-constructed capped far arms have the genuine selected residue product bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def dysonSelectedCappedResidueProductBounds {α β : ℝ}
    (S : ℝ → ℂ) (GA GB : VerticalGraph) (R δ P : ℝ) (γ : DysonContourArc α β) (left : Bool) : Prop :=
  let cPlain := fun r => (if left then verticalGraphCutValue GA (S r) else 1-verticalGraphCutValue GA (S r))*deriv S r
  let cExp := fun r => (if left then verticalGraphCutValue GB (S r) else 1-verticalGraphCutValue GB (S r))*deriv S r
  let JPlain := fun p => selectedPoleProductKernel (0:ℝ) 1 S γ.path γ.velocity cPlain false p-
    selectedPoleProductKernel (0:ℝ) 1 S γ.path γ.velocity cPlain true p
  let JExp := fun p => selectedPoleProductKernel δ (if left then -1 else 1) S γ.path γ.velocity cExp false p-
    selectedPoleProductKernel δ (if left then -1 else 1) S γ.path γ.velocity cExp true p
  IntegrableOn JPlain (Icc (-R) R ×ˢ Icc α β) ((volume : Measure ℝ).prod volume) ∧
    |(∫ p in Icc (-R) R ×ˢ Icc α β,JPlain p ∂((volume : Measure ℝ).prod volume)).re| ≤ 160 ∧
    IntegrableOn JExp (Icc (-R) R ×ˢ Icc α β) ((volume : Measure ℝ).prod volume) ∧
    |(∫ p in Icc (-R) R ×ˢ Icc α β,JExp p ∂((volume : Measure ℝ).prod volume)).re| ≤ 1600*Real.log P

theorem eventually_exists_dyson_source_capped_residue_products {m : ℕ}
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
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (GA GB : VerticalGraph) {BA BB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hBB : ∀ y,|(GB.path y).re| ≤ BB)
    (hGA : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (hRight₁ : Tendsto (fun r => (S₁ r).re) atTop atTop)
    (hLeft₁ : Tendsto (fun r => (S₁ r).re) atBot atBot)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁)
    (hGASaddle : GA.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hGBSaddle : GB.path v₂=stieltjesSpectralPoint u₂ v₂)
    (hOwnCut₁ : ∀ r,(GA.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(GB.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hVel₁ : Continuous (deriv S₁))
    (hNe : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hVel₂ : Continuous (deriv S₂))
    (hRight₂ : Tendsto (fun r => (S₂ r).re) atTop atTop)
    (hLeft₂ : Tendsto (fun r => (S₂ r).re) atBot atBot) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let rFar := dysonResidueRadialCutoff x u₂ v₂ P
    let δ := |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|/t
    ∀ᶠ T : ℝ in atTop,rFar ≤ T ∧
      ∃ L : DysonContourArc (-T-1) (-rFar),∃ U : DysonContourArc rFar (T+1),
        L.path (-T-1)=((S₂ (-T)).re:ℂ) ∧ L.path (-rFar)=S₂ (-rFar) ∧
        U.path rFar=S₂ rFar ∧ U.path (T+1)=((S₂ T).re:ℂ) ∧
        (∀ q ∈ Icc (-T-1) (-rFar),0 ≤ (L.path q).im ∧
          (L.path q).re < (GA.path (L.path q).im).re ∧ (L.path q).re < (GB.path (L.path q).im).re) ∧
        (∀ q ∈ Icc rFar (T+1),0 ≤ (U.path q).im ∧
          (GA.path (U.path q).im).re < (U.path q).re ∧ (GB.path (U.path q).im).re < (U.path q).re) ∧
        (∀ q ∈ Icc (-T-1) (-T),L.path q=
          verticalLinePoint (S₂ (-T)).re (affineIntervalParameter 0 (S₂ (-T)).im (-T-1) (-T) q)) ∧
        (∀ q ∈ Icc (-T) (-rFar),L.path q=S₂ q) ∧
        (∀ q ∈ Icc rFar T,U.path q=S₂ q) ∧
        (∀ q ∈ Icc T (T+1),U.path q=
          verticalLinePoint (S₂ T).re (affineIntervalParameter (S₂ T).im 0 T (T+1) q)) ∧
        dysonSelectedCappedResidueProductBounds S₁ GA GB R δ P L true ∧
        dysonSelectedCappedResidueProductBounds S₁ GA GB R δ P U false := by
  intro R rFar δ
  have hProducts {α β : ℝ} (hαβ : α ≤ β) (γ : DysonContourArc α β) (left : Bool)
      (hNonneg : ∀ q ∈ Icc α β,0 ≤ (γ.path q).im)
      (hEnds : if left then γ.path β=S₂ (-rFar) ∧ (γ.path α).im=0
        else γ.path α=S₂ rFar ∧ (γ.path β).im=0)
      (hSideA : ∀ q ∈ Icc α β,if left then
        (γ.path q).re < (GA.path (γ.path q).im).re else (GA.path (γ.path q).im).re < (γ.path q).re)
      (hSideB : ∀ q ∈ Icc α β,if left then
        (γ.path q).re < (GB.path (γ.path q).im).re else (GB.path (γ.path q).im).re < (γ.path q).re) :
      dysonSelectedCappedResidueProductBounds S₁ GA GB R δ P γ left := by
    have hPlain := dyson_selected_real_capped_plain_product_integrable_bound x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hInv hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂ hPhase₁ hPhase₂ GA GB
      hGA hGB hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂ hCenters hVel₁ left hαβ γ hNonneg hEnds hSideA
    have hExp := dyson_selected_real_capped_exponential_product_integrable_bound x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
      hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
      hCenters hVel₁ hNe left hαβ γ hNonneg hEnds hSideB
    exact ⟨hPlain.1,hPlain.2,hExp.1,hExp.2⟩
  have hArcs := eventually_exists_dyson_source_simultaneous_real_capped_far_arcs x ht hv₁ hv₂ hMass₁ hMass₂
    hP hN hT hInv hA hAP hX ha hb hShift GA hBA hGA GB hBB hGB S₂ hDiff₂ hVel₂ hUpper₂ hPhase₂ hRight₂ hLeft₂
  filter_upwards [hArcs] with T hArcs
  obtain ⟨hOrder,L,U,hLStart,hLEnd,hUStart,hUEnd,hLData,hUData,hLCap,hLRadial,hURadial,hUCap⟩ := hArcs
  have hLP : dysonSelectedCappedResidueProductBounds S₁ GA GB R δ P L true :=
    hProducts (by linarith only [hOrder] : -T-1 ≤ -rFar) L true (fun q hq => (hLData q hq).1)
      ⟨hLEnd,by rw [hLStart];exact Complex.ofReal_im _⟩
      (fun q hq => (hLData q hq).2.1) (fun q hq => (hLData q hq).2.2)
  have hUP : dysonSelectedCappedResidueProductBounds S₁ GA GB R δ P U false :=
    hProducts (by linarith only [hOrder] : rFar ≤ T+1) U false (fun q hq => (hUData q hq).1)
      ⟨hUStart,by rw [hUEnd];exact Complex.ofReal_im _⟩
      (fun q hq => (hUData q hq).2.1) (fun q hq => (hUData q hq).2.2)
  exact ⟨hOrder,L,U,hLStart,hLEnd,hUStart,hUEnd,hLData,hUData,hLCap,hLRadial,hURadial,hUCap,hLP,hUP⟩

end
end AggarwalHuang
