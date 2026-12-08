import AggarwalHuang.DysonNormalizedCappedFarCells

/-! # The actual normalized four far cells have genuine joint L1 and the source corner budgets -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_normalized_capped_far_cells_source_integrable_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P T cL cR : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (GA GB : VerticalGraph)
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA (dysonResidueRadialCutoff x u₁ v₁ P) T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB (dysonResidueRadialCutoff x u₂ v₂ P) T)
    (W : DysonCommonCappedResidueWindow x S₁ S₂ GA GB
      (dysonResidueRadialCutoff x u₁ v₁ P) (dysonResidueRadialCutoff x u₂ v₂ P) T P cL cR C₁ C₂)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re) :
    let K := dysonNormalizedFullResidueKernel x GA GB t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR cL
    (∀ lowLeft highLeft reflect : Bool,
      IntegrableOn (dysonNativeProductKernel (C₂.selectArc lowLeft)
        (if reflect then (C₁.selectArc highLeft).conjugate else C₁.selectArc highLeft) K)
        (Icc (if lowLeft then -T-1 else dysonResidueRadialCutoff x u₂ v₂ P)
            (if lowLeft then -dysonResidueRadialCutoff x u₂ v₂ P else T+1) ×ˢ
          Icc (if highLeft then -T-1 else dysonResidueRadialCutoff x u₁ v₁ P)
            (if highLeft then -dysonResidueRadialCutoff x u₁ v₁ P else T+1)) (volume.prod volume)) ∧
    ∀ lowLeft highLeft : Bool,
      |((C₂.selectArc lowLeft).integral (fun z => (C₁.selectArc highLeft).integral (K z))-
        (C₂.selectArc lowLeft).integral (fun z => (C₁.selectArc highLeft).conjugate.integral (K z))).re| ≤
        if lowLeft=highLeft then 0 else if lowLeft then 19*Real.log P else 1000*Real.log P := by
  intro K
  refine ⟨fun lowLeft highLeft reflect => dyson_normalized_capped_far_cells_integrable x hEvenA hEvenB ht
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) C₁ C₂ W lowLeft highLeft reflect,?_⟩
  intro lowLeft highLeft
  have hEq₀ := dyson_normalized_capped_far_integral_eq_model x hEvenA hEvenB ht
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) C₁ C₂ W lowLeft highLeft false
  have hEq₁ := dyson_normalized_capped_far_integral_eq_model x hEvenA hEvenB ht
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) C₁ C₂ W lowLeft highLeft true
  simp only [Bool.false_eq_true,↓reduceIte] at hEq₀
  simp only [↓reduceIte] at hEq₁
  change |((C₂.selectArc lowLeft).integral (fun z => (C₁.selectArc highLeft).integral
      (dysonNormalizedFullResidueKernel x GA GB t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR cL z))-
    (C₂.selectArc lowLeft).integral (fun z => (C₁.selectArc highLeft).conjugate.integral
      (dysonNormalizedFullResidueKernel x GA GB t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR cL z))).re| ≤ _
  rw [hEq₀,hEq₁]
  have hBase := dyson_capped_far_rectangle_source_bounds x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hOrder hP hN hT hInv ha hb hShift hCenters S₁ S₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ GA GB C₁ C₂
  have hShiftPos : dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂=(10000*P^10)⁻¹ := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hOrder)] using hShift
  have hCoef : (((dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁)/t:ℝ):ℂ)=
      -(((10000*P^10)⁻¹/t:ℝ):ℂ) := by
    rw [show dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁=
      -(dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂) by ring,hShiftPos,neg_div,Complex.ofReal_neg]
  cases lowLeft <;> cases highLeft
  · simp [dysonFarResidueArmKernel,DysonContourArc.integral]
  · simpa only [dysonFarResidueArmKernel,DysonRealCappedFarArcPair.selectArc,Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte,hCoef] using hBase.2
  · simpa only [dysonFarResidueArmKernel,DysonRealCappedFarArcPair.selectArc,Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte,one_div,inv_pow] using hBase.1
  · simp [dysonFarResidueArmKernel,DysonContourArc.integral]

end
end AggarwalHuang
