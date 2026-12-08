import AggarwalHuang.DysonSourceResidueNineCellBounds
import AggarwalHuang.DysonCappedFarResidueSourceBudget
import AggarwalHuang.DysonRadialAscentEventualBound
import AggarwalHuang.DysonPhysicalCappedEnclosing

/-! # Actual source data construct enclosing contours with the complete residue budget -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem eventually_exists_dyson_source_capped_residue_enclosing_bound {m : ℕ}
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
    let K := dysonNormalizedFullResidueKernel x GA GB t a b
    ∀ᶠ T : ℝ in atTop,∃ C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T,
      ∃ C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T,∃ cL cR,
        DysonCommonCappedResidueWindow x S₁ S₂ GA GB r₁ r₂ T P cL cR C₁ C₂ ∧
        r₁ < T ∧ r₂ < T ∧
      ∃ Γ : DysonEnclosingContour (S₂ (-T)).re (S₂ T).re,
      ∃ Δ : DysonEnclosingContour (S₁ (-T)).re (S₁ T).re,
        Γ.lower=Γ.upper.conjugate ∧ Δ.lower=Δ.upper.conjugate ∧
        (∀ i,x i ∈ Ioo (S₂ (-T)).re (S₂ T).re) ∧
        (∀ i,x i ∈ Ioo (S₁ (-T)).re (S₁ T).re) ∧
        Integrable (dysonNativeProductKernel Γ.upper Δ.upper (K cR cL))
          ((volume.restrict (Ioc (S₂ (-T)).re (S₂ T).re)).prod
            (volume.restrict (Ioc (S₁ (-T)).re (S₁ T).re))) ∧
        Integrable (dysonNativeProductKernel Γ.upper Δ.upper.conjugate (K cR cL))
          ((volume.restrict (Ioc (S₂ (-T)).re (S₂ T).re)).prod
            (volume.restrict (Ioc (S₁ (-T)).re (S₁ T).re))) ∧
        |(Γ.integral (fun z => Δ.integral (K cR cL z))).re| ≤
          1000000000000000000*(Real.log P)^4 ∧
        ∃ c d C D : ℝ,(S₂ (-T)).re < c ∧ c < d ∧ d < (S₂ T).re ∧
          (S₁ (-T)).re < C ∧ C < D ∧ D < (S₁ T).re ∧
          (let Q := dysonCappedPhysicalPieces S₂ hDiff₂ hVel₂ (-T) T (S₂ (-T)) (S₂ T)
           ∀ i : Fin 3,EqOn (fun q => (Q i).2.2.path
             (affineIntervalParameter (Q i).1 (Q i).2.1
               (threePieceIntervalLower (S₂ (-T)).re c d i)
               (threePieceIntervalUpper c d (S₂ T).re i) q)) Γ.upper.path
             (Icc (threePieceIntervalLower (S₂ (-T)).re c d i)
               (threePieceIntervalUpper c d (S₂ T).re i))) ∧
          (let Q := dysonCappedPhysicalPieces S₁ hDiff₁ hVel₁ (-T) T (S₁ (-T)) (S₁ T)
           ∀ i : Fin 3,EqOn (fun q => (Q i).2.2.path
             (affineIntervalParameter (Q i).1 (Q i).2.1
               (threePieceIntervalLower (S₁ (-T)).re C D i)
               (threePieceIntervalUpper C D (S₁ T).re i) q)) Δ.upper.path
             (Icc (threePieceIntervalLower (S₁ (-T)).re C D i)
               (threePieceIntervalUpper C D (S₁ T).re i))) := by
  intro r₁ r₂ a b K
  have hNine := eventually_exists_dyson_source_residue_nine_cell_bounds x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hOrder hVel₂ hRight₂ hLeft₂ hEvenA hEvenB
  have hXCap (i) : |x i| ≤ P := (hX i).trans hAP
  have hBound₁ := eventually_dyson_radial_ascent_core_bounded_right x ht
    (norm_nonneg (dysonSaddleHessian x u₁ v₁)) hXCap ha
    (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)) S₁ hDiff₁ hUpper₁ hPhase₁ hRight₁ hLeft₁
  have hBound₂ := eventually_dyson_radial_ascent_core_bounded_right x ht
    (norm_nonneg (dysonSaddleHessian x u₂ v₂)) hXCap hb
    (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) S₂ hDiff₂ hUpper₂ hPhase₂ hRight₂ hLeft₂
  have hLeftFar₁ := (hLeft₁.comp tendsto_neg_atTop_atBot).eventually_le_atBot (-A-1)
  have hLeftFar₂ := (hLeft₂.comp tendsto_neg_atTop_atBot).eventually_le_atBot (-A-1)
  filter_upwards [hNine,hBound₁,hBound₂,hRight₁.eventually_ge_atTop (A+1),
    hRight₂.eventually_ge_atTop (A+1),hLeftFar₁,hLeftFar₂,eventually_gt_atTop (0:ℝ)]
    with T hCells hB₁ hB₂ hR₁ hR₂ hL₁ hL₂ hTpos
  dsimp only [Function.comp_apply] at hL₁ hL₂
  obtain ⟨C₁,C₂,cL,cR,W,hT₁,hT₂,hNine⟩ := hCells
  have hEnds₁ : (S₁ (-T)).re < (S₁ T).re := by linarith only [hL₁,hR₁,hA]
  have hEnds₂ : (S₂ (-T)).re < (S₂ T).re := by linarith only [hL₂,hR₂,hA]
  obtain ⟨Γ,hΓ,c,d,hAc,hcd,hdB,hU⟩ := exists_dyson_enclosing_with_physical_piece_paths
    S₂ hDiff₂ hVel₂ hUpper₂ (by linarith only [hTpos] : -T ≤ T) hEnds₂ hB₂
  obtain ⟨Δ,hΔ,C,D,hAC,hCD,hDB,hV⟩ := exists_dyson_enclosing_with_physical_piece_paths
    S₁ hDiff₁ hVel₁ hUpper₁ (by linarith only [hTpos] : -T ≤ T) hEnds₁ hB₁
  have hP0 : 0 < P := by linarith only [hP]
  have hr₁ : 0 ≤ r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1.le
  have hr₂ : 0 ≤ r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ hP0).1.le
  have hBudget := Γ.normalizedResidue_integral_log_four_of_source_nine_cells Δ hΓ hΔ
    hAc hcd hdB hAC hCD hDB S₁ S₂ hDiff₁ hVel₁ hDiff₂ hVel₂ hUpper₁ hUpper₂ GA GB C₁ C₂
    hr₁ hr₂ hT₁ hT₂ hEvenA hEvenB x t a b cR cL P hP hU hV hNine
  have hNodes₁ (i) : x i ∈ Ioo (S₁ (-T)).re (S₁ T).re := by
    have h := abs_le.mp (hX i)
    constructor <;> linarith only [hL₁,hR₁,h.1,h.2]
  have hNodes₂ (i) : x i ∈ Ioo (S₂ (-T)).re (S₂ T).re := by
    have h := abs_le.mp (hX i)
    constructor <;> linarith only [hL₂,hR₂,h.1,h.2]
  exact ⟨C₁,C₂,cL,cR,W,hT₁,hT₂,Γ,Δ,hΓ,hΔ,hNodes₂,hNodes₁,
    hBudget.1,hBudget.2.1,hBudget.2.2,c,d,C,D,hAc,hcd,hdB,hAC,hCD,hDB,hU,hV⟩

end
end AggarwalHuang
