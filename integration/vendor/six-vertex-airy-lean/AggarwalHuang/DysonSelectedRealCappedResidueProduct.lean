import AggarwalHuang.DysonSelectedRealCappedResidueStrip
import AggarwalHuang.DysonSelectedSmallCoreWeight
import AggarwalHuang.SelectedPoleOrientation

/-! # Genuine finite capped native residue products and their signed source bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_selected_real_capped_plain_product_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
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
    (GA GB : VerticalGraph)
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
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁)
    (hGASaddle : GA.path v₁=stieltjesSpectralPoint u₁ v₁)
    (hGBSaddle : GB.path v₂=stieltjesSpectralPoint u₂ v₂)
    (hOwnCut₁ : ∀ r,(GA.path (S₁ r).im).re < (S₁ r).re ↔ 0 < r)
    (hOwnCut₂ : ∀ r,(GB.path (S₂ r).im).re < (S₂ r).re ↔ 0 < r)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hVel₁ : Continuous (deriv S₁))
    (left : Bool)
    {α β : ℝ} (hαβ : α ≤ β) (γ : DysonContourArc α β)
    (hNonneg : ∀ q ∈ Icc α β,0 ≤ (γ.path q).im)
    (hEnds : if left then
      γ.path β=S₂ (-dysonResidueRadialCutoff x u₂ v₂ P) ∧ (γ.path α).im=0 else
      γ.path α=S₂ (dysonResidueRadialCutoff x u₂ v₂ P) ∧ (γ.path β).im=0)
    (hSide : ∀ q ∈ Icc α β,if left then
      (γ.path q).re < (GA.path (γ.path q).im).re else
      (GA.path (γ.path q).im).re < (γ.path q).re) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let τ := fun r => if left then verticalGraphCutValue GA (S₁ r) else 1-verticalGraphCutValue GA (S₁ r)
    let c := fun r => τ r*deriv S₁ r
    let J := fun p => selectedPoleProductKernel (0:ℝ) 1 S₁ γ.path γ.velocity c false p-
      selectedPoleProductKernel (0:ℝ) 1 S₁ γ.path γ.velocity c true p
    IntegrableOn J (Icc (-R) R ×ˢ Icc α β) ((volume : Measure ℝ).prod volume) ∧
      |(∫ p in Icc (-R) R ×ˢ Icc α β,J p ∂((volume : Measure ℝ).prod volume)).re| ≤ 160 := by
  intro R τ c J
  have hWeak : ∀ q ∈ Icc α β,if left then
      (γ.path q).re ≤ (GA.path (γ.path q).im).re else
      (GA.path (γ.path q).im).re < (γ.path q).re := by
    intro q hq
    cases left
    · exact hSide q hq
    · exact (hSide q hq).le
  have hBound := dyson_selected_real_capped_plain_strip_integrable_bound x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hInv hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂ hPhase₁ hPhase₂ GA GB
    hGA hGB hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂ hCenters hVel₁ left hαβ γ hNonneg hEnds hWeak
  have hc : IntegrableOn c (Icc (-R) R) volume :=
    dyson_selected_small_core_weight_integrable x ht hv₁ hMass₁ k₁ hBand₁ hP
      S₁ hDiff₁ hVel₁ hUpper₁ hPhase₁ GA left
  have hCore (r : ℝ) (_hr : r ∈ Icc (-R) R) (hr : c r ≠ 0) :
      if left then (GA.path (S₁ r).im).re ≤ (S₁ r).re else
      (S₁ r).re ≤ (GA.path (S₁ r).im).re :=
    selected_cut_weight_weak_opposite_side GA S₁ (deriv S₁) left r hr
  have hI (e : Bool) : IntegrableOn (selectedPoleProductKernel (0:ℝ) 1 S₁ γ.path γ.velocity c e)
      (Icc (-R) R ×ˢ Icc α β) ((volume : Measure ℝ).prod volume) :=
    selectedNativePoleProductKernel_integrable hαβ GA S₁ c γ hDiff₁.continuous.continuousOn hc
      (fun r _ => hUpper₁ r) hNonneg left e hSide hCore
  apply selectedNativePoleProductKernel_real_integral_bound hαβ γ S₁ c (hI false) (hI true)
  simpa only [selected_plain_pole_orientation] using hBound.2

theorem dyson_selected_real_capped_exponential_product_integrable_bound {m : ℕ}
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
    (hNe : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂) (left : Bool)
    {α β : ℝ} (hαβ : α ≤ β) (γ : DysonContourArc α β)
    (hNonneg : ∀ q ∈ Icc α β,0 ≤ (γ.path q).im)
    (hEnds : if left then
      γ.path β=S₂ (-dysonResidueRadialCutoff x u₂ v₂ P) ∧ (γ.path α).im=0 else
      γ.path α=S₂ (dysonResidueRadialCutoff x u₂ v₂ P) ∧ (γ.path β).im=0)
    (hSide : ∀ q ∈ Icc α β,if left then
      (γ.path q).re < (GB.path (γ.path q).im).re else
      (GB.path (γ.path q).im).re < (γ.path q).re) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let δ := |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|/t
    let τ := fun r => if left then verticalGraphCutValue GB (S₁ r) else 1-verticalGraphCutValue GB (S₁ r)
    let c := fun r => τ r*deriv S₁ r
    let J := fun p => selectedPoleProductKernel δ (if left then -1 else 1) S₁ γ.path γ.velocity c false p-
      selectedPoleProductKernel δ (if left then -1 else 1) S₁ γ.path γ.velocity c true p
    IntegrableOn J (Icc (-R) R ×ˢ Icc α β) ((volume : Measure ℝ).prod volume) ∧
      |(∫ p in Icc (-R) R ×ˢ Icc α β,J p ∂((volume : Measure ℝ).prod volume)).re| ≤ 1600*Real.log P := by
  intro R δ τ c J
  have hWeak : ∀ q ∈ Icc α β,if left then
      (γ.path q).re ≤ (GB.path (γ.path q).im).re else
      (GB.path (γ.path q).im).re < (γ.path q).re := by
    intro q hq
    cases left
    · exact hSide q hq
    · exact (hSide q hq).le
  have hBound := dyson_selected_real_capped_exponential_strip_integrable_bound x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hNe left hαβ γ hNonneg hEnds hWeak
  have hc : IntegrableOn c (Icc (-R) R) volume :=
    dyson_selected_small_core_weight_integrable x ht hv₁ hMass₁ k₁ hBand₁ hP
      S₁ hDiff₁ hVel₁ hUpper₁ hPhase₁ GB left
  have hCore (r : ℝ) (_hr : r ∈ Icc (-R) R) (hr : c r ≠ 0) :
      if left then (GB.path (S₁ r).im).re ≤ (S₁ r).re else
      (S₁ r).re ≤ (GB.path (S₁ r).im).re :=
    selected_cut_weight_weak_opposite_side GB S₁ (deriv S₁) left r hr
  have hI (e : Bool) : IntegrableOn (selectedPoleProductKernel δ (if left then -1 else 1) S₁ γ.path γ.velocity c e)
      (Icc (-R) R ×ˢ Icc α β) ((volume : Measure ℝ).prod volume) :=
    selectedNativePoleProductKernel_integrable hαβ GB S₁ c γ hDiff₁.continuous.continuousOn hc
      (fun r _ => hUpper₁ r) hNonneg left e hSide hCore
  apply selectedNativePoleProductKernel_real_integral_bound hαβ γ S₁ c (hI false) (hI true)
  simpa only [selected_exponential_pole_orientation] using hBound.2

end
end AggarwalHuang
