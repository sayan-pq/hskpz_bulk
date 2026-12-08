import AggarwalHuang.DysonCappedFarRectangleBounds
import AggarwalHuang.DysonSourceCappedResidueProducts

/-! # One actual capped contour pair carries every mixed-strip and far-rectangle source bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem eventually_exists_dyson_source_capped_far_rectangles {m : ℕ}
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
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|= (10000*P^10)⁻¹)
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
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hVel₂ : Continuous (deriv S₂))
    (hRight₂ : Tendsto (fun r => (S₂ r).re) atTop atTop)
    (hLeft₂ : Tendsto (fun r => (S₂ r).re) atBot atBot) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let δ := (10000*P^10)⁻¹/t
    ∀ᶠ T : ℝ in atTop,
      ∃ C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T,
      ∃ C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T,
        dysonSelectedCappedResidueProductBounds S₁ GA GB r₁ δ P C₂.leftArc true ∧
        dysonSelectedCappedResidueProductBounds S₁ GA GB r₁ δ P C₂.rightArc false ∧
        dysonSelectedCappedResidueProductBounds S₂ GB GA r₂ δ P C₁.leftArc true ∧
        dysonSelectedCappedResidueProductBounds S₂ GB GA r₂ δ P C₁.rightArc false ∧
        |(C₂.leftArc.integral (fun z => C₁.rightArc.integral (fun w => (z-w)⁻¹^2))-
          C₂.leftArc.integral (fun z => C₁.rightArc.conjugate.integral (fun w => (z-w)⁻¹^2))).re| ≤ 19*Real.log P ∧
        |(C₂.rightArc.integral (fun z => C₁.leftArc.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))-
          C₂.rightArc.integral (fun z => C₁.leftArc.conjugate.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))).re| ≤
            1000*Real.log P := by
  intro r₁ r₂ δ
  have hP0 : 0 < P := by linarith only [hP]
  have hNe : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂ := by
    intro he
    have hPos : 0 < (10000*P^10)⁻¹ := by positivity
    rw [he,sub_self,abs_zero] at hShift
    linarith only [hShift,hPos]
  have hRevShift : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁|=(10000*P^10)⁻¹ := by
    rw [abs_sub_comm]
    exact hShift
  have hRevCenters : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤
      8*P*|dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| := by
    simpa only [norm_sub_rev,abs_sub_comm] using hCenters
  have hArcs₂ := eventually_exists_dyson_source_capped_residue_products x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hNe hVel₂ hRight₂ hLeft₂
  have hArcs₁ := eventually_exists_dyson_source_capped_residue_products x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hRevShift.le S₂ S₁ hDiff₂ hDiff₁ hUpper₂ hUpper₁ hZero₁
    hPhase₂ hPhase₁ GB GA hBB hBA hGB hGA hRight₂ hLeft₂ hZero₂ hGBSaddle hGASaddle hOwnCut₂ hOwnCut₁
    hRevCenters hVel₂ hNe.symm hVel₁ hRight₁ hLeft₁
  filter_upwards [hArcs₁,hArcs₂] with T hArcs₁ hArcs₂
  obtain ⟨hOrd₁,L₁,U₁,hLStart₁,hLEnd₁,hUStart₁,hUEnd₁,hLData₁,hUData₁,hLCap₁,hLRadial₁,hURadial₁,hUCap₁,hPL₁,hPU₁⟩ := hArcs₁
  obtain ⟨hOrd₂,L₂,U₂,hLStart₂,hLEnd₂,hUStart₂,hUEnd₂,hLData₂,hUData₂,hLCap₂,hLRadial₂,hURadial₂,hUCap₂,hPL₂,hPU₂⟩ := hArcs₂
  let C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T :=
    ⟨hOrd₁,L₁,U₁,hLStart₁,hLEnd₁,hUStart₁,hUEnd₁,hLData₁,hUData₁,hLCap₁,hLRadial₁,hURadial₁,hUCap₁⟩
  let C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T :=
    ⟨hOrd₂,L₂,U₂,hLStart₂,hLEnd₂,hUStart₂,hUEnd₂,hLData₂,hUData₂,hLCap₂,hLRadial₂,hURadial₂,hUCap₂⟩
  refine ⟨C₁,C₂,?_,?_,?_,?_,?_⟩
  · simpa only [hShift] using hPL₂
  · simpa only [hShift] using hPU₂
  · simpa only [hRevShift] using hPL₁
  · simpa only [hRevShift] using hPU₁
  · exact dyson_capped_far_rectangle_source_bounds x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hOrder hP hN hT hInv ha hb hShift hCenters S₁ S₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ GA GB C₁ C₂

end
end AggarwalHuang
