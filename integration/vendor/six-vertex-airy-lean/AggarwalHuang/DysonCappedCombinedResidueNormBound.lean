import AggarwalHuang.DysonCappedCombinedResidueSourceBound

/-! # Whole enclosing norm bounds for the actual source residue product -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

theorem DysonCappedCombinedCovarianceData.norm_normalized_residue_integral_eq_abs_re {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (hI : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
        (if f then C.second.upper.conjugate else C.second.upper)
        (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod
        (volume.restrict (Ioc (S_a (-T)).re (S_a T).re)))) :
    ‖C.first.integral (fun z => C.second.integral
      (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))‖=
      |(C.first.integral (fun z => C.second.integral
        (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))).re| := by
  have hReal := C.first.integral_integral_eq_two_real_sectors_of_upper_product_integrable
    (C.first_splits.1.trans (C.first_splits.2.1.trans C.first_splits.2.2)).le
    (C.second_splits.1.trans (C.second_splits.2.1.trans C.second_splits.2.2)).le
    C.second C.first_reflection C.second_reflection
    (dysonNormalizedFullResidueKernel x GA GB t a b cR cL)
    (dysonNormalizedFullResidueKernel_conj x GA GB hEvenA hEvenB t a b cR cL)
    (hI false false) (hI false true)
  rw [hReal]
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]

theorem eventually_dyson_capped_combined_covariance_residue_norm_bound {m : ℕ}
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
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,∀ cL cR : ℝ,
      ∀ C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S₂ S₁ hDiff₂ hVel₂ hDiff₁ hVel₁,
      (∀ e f : Bool,Integrable
        (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
          (if f then C.second.upper.conjugate else C.second.upper)
          (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
        ((volume.restrict (Ioc (S₂ (-T)).re (S₂ T).re)).prod
          (volume.restrict (Ioc (S₁ (-T)).re (S₁ T).re)))) ∧
      (∀ e f : Bool,Integrable
        (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
          (if f then C.second.upper.conjugate else C.second.upper)
          (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
        ((volume.restrict (Ioc (S₂ (-T)).re (S₂ T).re)).prod
          (volume.restrict (Ioc (S₁ (-T)).re (S₁ T).re)))) ∧
      ‖C.first.integral (fun z => C.second.integral
        (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))‖ ≤
          1000000000000000000*(Real.log P)^4 ∧
      ‖C.first.integral (fun z => C.second.integral
        (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))‖ ≤
          ‖((2*Real.pi*I:ℂ)^2*(t:ℂ)^2)‖*(1000000000000000000*(Real.log P)^4) := by
  intro a b
  have hSrc := eventually_dyson_capped_combined_covariance_residue_bound x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₂
    hPhase₁ hPhase₂ GA GB hBA hBB hGA hGB hRight₁ hLeft₁ hZero₁ hGASaddle hGBSaddle hOwnCut₁ hOwnCut₂
    hCenters hVel₁ hOrder hVel₂ hRight₂ hLeft₂ hEvenA hEvenB
  filter_upwards [hSrc] with T hData cL cR C
  obtain ⟨hI,hB⟩ := hData cL cR C
  have hNorm : ‖C.first.integral (fun z => C.second.integral
      (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z))‖ ≤
        1000000000000000000*(Real.log P)^4 := by
    rw [C.norm_normalized_residue_integral_eq_abs_re hEvenA hEvenB hI]
    exact hB
  refine ⟨hI,C.original_residue_products_integrable_of_normalized hI,hNorm,?_⟩
  rw [C.original_residue_integral_eq_normalized,norm_mul]
  exact mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)

end
end AggarwalHuang
