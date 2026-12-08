import AggarwalHuang.DysonSourceCappedFarRectangles
import AggarwalHuang.DysonCappedMixedResidueCellBound
import AggarwalHuang.DysonCommonCappedResidueWindow

/-! # Original mixed residue cells have source-only logarithmic bounds on actual capped contours -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

def dysonOriginalFirstMixedResidueCellBound {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cR cL : ℝ) (X : ℝ → ℂ) (R P : ℝ) {α β : ℝ} (γ : DysonContourArc α β) : Prop :=
  let E := Icc (-R) R ×ˢ Icc α β
  let K := fun e => dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X (deriv X) γ.path γ.velocity e
  (∀ e,IntegrableOn (K e) E (volume.prod volume)) ∧
    |(∫ p in E,K false p-K true p ∂volume.prod volume).re| ≤ 100000000000000000*(Real.log P)^4

def dysonOriginalSecondMixedResidueCellBound {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cR cL : ℝ) (X : ℝ → ℂ) (R P : ℝ) {α β : ℝ} (γ : DysonContourArc α β) : Prop :=
  let E := Icc (-R) R ×ˢ Icc α β
  let K := fun e => dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL X (deriv X) γ.path γ.velocity e
  (∀ e,IntegrableOn (K e) E (volume.prod volume)) ∧
    |(∫ p in E,K false p-K true p ∂volume.prod volume).re| ≤ 100000000000000000*(Real.log P)^4

theorem eventually_exists_dyson_source_original_mixed_residue_bounds {m : ℕ}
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
        (∀ left,dysonOriginalFirstMixedResidueCellBound x GA GB t a b cR cL S₁ r₁ P (C₂.selectArc left)) ∧
        (∀ left,dysonOriginalSecondMixedResidueCellBound x GA GB t a b cR cL S₂ r₂ P (C₁.selectArc left)) := by
  intro r₁ r₂ a b
  let δ := (10000*P^10)⁻¹/t
  let B := 4000000000000000*(Real.log P)^4+1
  let τ := fun z => verticalGraphCutValue GA z*(1-verticalGraphCutValue GB z)
  have hτ : Measurable τ := (measurable_verticalGraphCutValue GA).mul
    (measurable_const.sub (measurable_verticalGraphCutValue GB))
  have hτBound (z : ℂ) : ‖τ z‖ ≤ 1 := by
    dsimp only [τ]
    rw [norm_mul,norm_sub_rev (1:ℂ)]
    have h := mul_le_mul (norm_verticalGraphCutValue_le_one GA z)
      (norm_verticalGraphCutValue_sub_one_le_one GB z) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa only [one_mul] using h
  have hDifferent (z : ℂ) (hNe : τ z ≠ 0) : verticalGraphCutValue GA z ≠ verticalGraphCutValue GB z := by
    by_cases hGAz : (GA.path z.im).re < z.re <;> by_cases hGBz : (GB.path z.im).re < z.re <;>
      simp [τ,verticalGraphCutValue,hGAz,hGBz] at hNe ⊢
  have hδ : δ=(a-b)/t := by
    dsimp only [δ,a,b]
    rw [←hShift,abs_of_nonneg (sub_nonneg.mpr hOrder)]
  have hRectangles := eventually_exists_dyson_source_capped_far_rectangles x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hOrder hVel₂ hRight₂ hLeft₂
  have hWindows := eventually_exists_dyson_common_capped_residue_window (P:=P) (r₁:=r₁) (r₂:=r₂)
    (GA:=GA) (GB:=GB) x hDiff₁.continuous hDiff₂.continuous hUpper₁ hUpper₂ hX hRight₁ hLeft₁ hRight₂ hLeft₂
  have hGaussian₁ (left e : Bool) := dyson_actual_capped_gaussian_residue_strip_integrable_log_four
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le
    S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂ hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁
    τ hτ hτBound hDifferent left e hVel₁ hVel₂ (-r₁) r₁
  have hGaussian₂ (left e : Bool) := dyson_actual_capped_gaussian_residue_strip_integrable_log_four
    x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha
    (by simpa only [abs_sub_comm] using hShift.le)
    S₂ S₁ hDiff₂ hDiff₁ hUpper₂ hUpper₁ hZero₁ hPhase₂ hPhase₁ GB GA hBB hBA hGB hGA hRight₂ hLeft₂
    τ hτ hτBound (fun z hz => (hDifferent z hz).symm) left e hVel₂ hVel₁ (-r₂) r₂
  have hGaussians₁ := Filter.eventually_all.mpr (fun left : Bool =>
    Filter.eventually_all.mpr (fun e : Bool => hGaussian₁ left e))
  have hGaussians₂ := Filter.eventually_all.mpr (fun left : Bool =>
    Filter.eventually_all.mpr (fun e : Bool => hGaussian₂ left e))
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hSq : Real.log P ≤ (Real.log P)^2 := by
    have hM := mul_nonneg (show 0 ≤ Real.log P by linarith only [hLog])
      (show 0 ≤ Real.log P-1 by linarith only [hLog])
    nlinarith only [hM]
  have hFourth : (Real.log P)^2 ≤ (Real.log P)^4 := by
    have hM := mul_nonneg (sq_nonneg (Real.log P))
      (show 0 ≤ (Real.log P)^2-1 by linarith only [hSq,hLog])
    nlinarith only [hM]
  have hBudget (left : Bool) : (if left then 160 else 1600*Real.log P)+B+B ≤ 100000000000000000*(Real.log P)^4 := by
    dsimp only [B]
    cases left <;> simp only [Bool.false_eq_true,↓reduceIte] <;> nlinarith only [hLog,hSq,hFourth]
  have hBudget₂ (left : Bool) : (if left then 1600*Real.log P else 160)+B+B ≤ 100000000000000000*(Real.log P)^4 := by
    cases left
    · simpa only [Bool.false_eq_true,↓reduceIte] using hBudget true
    · simpa only [Bool.false_eq_true,↓reduceIte] using hBudget false
  filter_upwards [hRectangles,hWindows,hGaussians₁,hGaussians₂] with T hRects hWins hG₁ hG₂
  obtain ⟨C₁,C₂,hPL₂,hPU₂,hPL₁,hPU₁,-,-⟩ := hRects
  obtain ⟨cL,cR,hWin⟩ := hWins C₁ C₂
  refine ⟨C₁,C₂,cL,cR,hWin,?_,?_⟩
  · intro left
    have hSel : dysonSelectedCappedResidueProductBounds S₁ GA GB r₁ δ P (C₂.selectArc left) left := by
      cases left
      · exact hPU₂
      · exact hPL₂
    have hBound := dyson_capped_first_mixed_residue_cell_bound x GA GB hEvenA hEvenB ht
      a b cR cL δ P B r₁ r₂ T hδ S₁ S₂ hDiff₁ hVel₁ hUpper₁ C₂ left
      hWin.core₁ (hWin.far₂ left) (hWin.nodes₂ left) hSel (fun e => hG₁ left e C₂)
    exact ⟨hBound.1,hBound.2.trans (hBudget left)⟩
  · intro left
    have hSel : dysonSelectedCappedResidueProductBounds S₂ GB GA r₂ δ P (C₁.selectArc left) left := by
      cases left
      · exact hPU₁
      · exact hPL₁
    have hBound := dyson_capped_second_mixed_residue_cell_bound x GA GB hEvenA hEvenB ht
      a b cR cL δ P B r₂ r₁ T hδ S₂ S₁ hDiff₂ hVel₂ hUpper₂ C₁ left
      hWin.core₂ (hWin.far₁ left) (hWin.nodes₁ left) hSel (fun e => hG₂ left e C₁)
    exact ⟨hBound.1,hBound.2.trans (hBudget₂ left)⟩

end
end AggarwalHuang
