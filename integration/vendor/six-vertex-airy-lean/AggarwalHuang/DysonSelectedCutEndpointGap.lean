import AggarwalHuang.DysonRadialCoreRealDisplacement
import AggarwalHuang.DysonResidueStripDiscrepancy

/-! # Actual cut selection separates every core point from the opposite far endpoint -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_radial_core_selected_cutoff_real_gaps {m : ℕ}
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
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|) :
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ r : ℝ,‖dysonSaddleHessian x u₁ v₁‖*r^2/2 ≤ (P^2)⁻¹ →
      (((GB.path (S₁ r).im).re < (S₁ r).re) → R/10 ≤ (S₁ r).re-(S₂ (-R)).re) ∧
      (((S₁ r).re ≤ (GB.path (S₁ r).im).re) → R/10 ≤ (S₂ R).re-(S₁ r).re) := by
  intro R
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨hR,hScale⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hReal₁ := dyson_radial_core_real_displacement x ht hv₁ hMass₁ k₁ hBand₁ hP
    GA hGASaddle hGA S₁ hDiff₁.continuous hZero₁ hUpper₁ hPhase₁ hOwnCut₁
  have hReal₂ := dyson_radial_core_real_displacement x ht hv₂ hMass₂ k₂ hBand₂ hP
    GB hGBSaddle hGB S₂ hDiff₂.continuous hZero₂ hUpper₂ hPhase₂ hOwnCut₂
  have hFarLeft : (S₂ (-R)).re ≤ u₂-R/4 := by
    have h := (hReal₂ (-R) (by simpa only [neg_sq] using hScale.le)).2 (neg_nonpos.mpr hR.le)
    linarith only [h]
  have hFarRight : u₂+R/4 ≤ (S₂ R).re := (hReal₂ R hScale.le).1 hR.le
  have hκ : ‖dysonSaddleHessian x u₂ v₂‖ ≤ 2*P :=
    (norm_dysonSaddleHessian_le x ht hv₂ hMass₂).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ) ≤ 2))
  have hCenterSmall := polynomial_window_centers_le_phase_radius_div_hundred hP1 hR.le hκ hScale hShift hCenters
  have hU : |u₂-u₁| ≤ R/100 := by
    have h := (Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)).trans hCenterSmall
    simpa only [Complex.sub_re,stieltjesSpectralPoint_re] using h
  have hTiny (r : ℝ)
      (hDiff : ((GB.path (S₁ r).im).re < (S₁ r).re) ≠ ((GA.path (S₁ r).im).re < (S₁ r).re)) :
      ‖dysonSaddleHessian x u₁ v₁‖*r^2/2 < (P^2)⁻¹/1000 :=
    dyson_radial_different_mixed_cuts_implies_small_phase x ht hv₂ hv₁ hMass₂ hMass₁
      hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift)
      GB GA hBB hBA hGB hGA S₁ hDiff₁.continuous hUpper₁ hPhase₁ hRight₁ hLeft₁ hDiff
  have hShiftRev : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    simpa only [abs_sub_comm] using hShift
  have hCentersRev : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤
      8*P*|dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| := by
    simpa only [norm_sub_rev,abs_sub_comm] using hCenters
  intro r hCore
  constructor
  · intro hCross
    by_cases hr : 0 ≤ r
    · have hOwn := (hReal₁ r hCore).1 hr
      linarith only [hOwn,hFarLeft,(abs_le.mp hU).2,hr,hR]
    · have hNotOwn : ¬ (GA.path (S₁ r).im).re < (S₁ r).re := by
        intro h
        have hPos := (hOwnCut₁ r).mp h
        linarith only [hr,hPos]
      have hDiff : ((GB.path (S₁ r).im).re < (S₁ r).re) ≠ ((GA.path (S₁ r).im).re < (S₁ r).re) := by
        intro heq
        exact hNotOwn (Eq.mp heq hCross)
      have hSmall := hTiny r hDiff
      exact dyson_tiny_phase_real_gap_of_left_endpoint x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁
        hP hInv hShiftRev hCentersRev hFarLeft (Or.inl rfl) (by positivity) hSmall.le (hUpper₁ r)
        (by simpa only [Complex.ofReal_one,mul_one] using hPhase₁ r)
  · intro hCross
    by_cases hr : r ≤ 0
    · have hOwn := (hReal₁ r hCore).2 hr
      linarith only [hOwn,hFarRight,(abs_le.mp hU).1,hr,hR]
    · have hOwn : (GA.path (S₁ r).im).re < (S₁ r).re := (hOwnCut₁ r).mpr (lt_of_not_ge hr)
      have hNotCross : ¬ (GB.path (S₁ r).im).re < (S₁ r).re := not_lt_of_ge hCross
      have hDiff : ((GB.path (S₁ r).im).re < (S₁ r).re) ≠ ((GA.path (S₁ r).im).re < (S₁ r).re) := by
        intro heq
        exact hNotCross (Eq.mpr heq hOwn)
      have hSmall := hTiny r hDiff
      exact dyson_tiny_phase_real_gap_of_right_endpoint x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁
        hP hInv hShiftRev hCentersRev hFarRight (Or.inl rfl) (by positivity) hSmall.le (hUpper₁ r)
        (by simpa only [Complex.ofReal_one,mul_one] using hPhase₁ r)

end
end AggarwalHuang
