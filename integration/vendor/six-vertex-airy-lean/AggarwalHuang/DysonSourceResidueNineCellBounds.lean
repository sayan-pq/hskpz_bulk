import AggarwalHuang.DysonResidueNineCellBounds
import AggarwalHuang.DysonNormalizedResidueCoreBlockBounds

/-! # Actual source data construct every residue block estimate on one capped contour pair -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2800000

theorem eventually_exists_dyson_source_residue_nine_cell_bounds {m : ℕ}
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
    (hLeft₂ : Tendsto (fun r => (S₂ r).re) atBot atBot)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,∃ C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T,
      ∃ C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T,∃ cL cR,
        DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂ ∧
        r₁ < T ∧ r₂ < T ∧
        dysonCappedResidueNineCellBounds x GA GB t a b cR cL P S₁ S₂ hDiff₁ hVel₁ hDiff₂ hVel₂ C₁ C₂ := by
  intro r₁ r₂ a b
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁,-⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,-⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hMixed := eventually_exists_dyson_source_original_mixed_residue_bounds x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hOrder hVel₂ hRight₂ hLeft₂ hEvenA hEvenB
  filter_upwards [hMixed,eventually_gt_atTop (max r₁ r₂)] with T hData hFarT
  obtain ⟨C₁,C₂,cL,cR,W,hFirst,hSecond⟩ := hData
  have hT₁ : r₁ < T := (le_max_left _ _).trans_lt hFarT
  have hT₂ : r₂ < T := (le_max_right _ _).trans_lt hFarT
  have hCore := dyson_normalized_residue_core_native_block_bounds x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv ha hb hShift hCenters GA GB hGA hGB S₁ S₂ hDiff₁ hDiff₂ hVel₁ hVel₂
    hUpper₁ hUpper₂ hPhase₁ hPhase₂ W.core₁ W.core₂
  have hFar := dyson_normalized_capped_far_cells_source_integrable_bounds x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hOrder hP hN hT hInv ha hb hShift hCenters S₁ S₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂
    GA GB C₁ C₂ W hEvenA hEvenB
  refine ⟨C₁,C₂,cL,cR,W,hT₁,hT₂,?_⟩
  exact dyson_capped_residue_nine_cell_bounds_of_actual_blocks x GA GB hEvenA hEvenB t a b cR cL P
    S₁ S₂ hDiff₁ hVel₁ hDiff₂ hVel₂ hr₁.le hr₂.le C₁ C₂ hCore.1 hCore.2 hFirst hSecond hFar.1 hFar.2

end
end AggarwalHuang
