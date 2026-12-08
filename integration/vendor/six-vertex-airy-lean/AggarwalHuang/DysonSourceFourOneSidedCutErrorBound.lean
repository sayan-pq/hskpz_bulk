import AggarwalHuang.DysonNativeFourCutDiscrepancyBound

/-! # All four original one-sided cut errors have one source-only bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2800000

def dysonFourOneSidedCutErrorSum {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b ra rb T : ℝ) (Sb Sa : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (hDerivB : Continuous (deriv Sb)) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa)) : ℂ :=
  let U₀ := c1DysonContourArc Sb hDiffB hDerivB (-rb) rb
  let V₀ := c1DysonContourArc Sa hDiffA hDerivA (-ra) ra
  let UL := c1DysonContourArc Sb hDiffB hDerivB (-T) (-rb)
  let UR := c1DysonContourArc Sb hDiffB hDerivB rb T
  let VL := c1DysonContourArc Sa hDiffA hDerivA (-T) (-ra)
  let VR := c1DysonContourArc Sa hDiffA hDerivA ra T
  let F₁ := dysonOneSidedFarCoreCutDiscrepancy x GA GB t a b true
  let F₂ := dysonOneSidedFarCoreCutDiscrepancy x GA GB t a b false
  dysonCovarianceOuterPrefactor t*(nativeFourReflectedDoubleIntegral UL V₀ F₁+
    nativeFourReflectedDoubleIntegral UR V₀ F₁+nativeFourReflectedDoubleIntegral U₀ VL F₂+
    nativeFourReflectedDoubleIntegral U₀ VR F₂)

theorem dyson_source_four_one_sided_cut_error_sum_bound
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
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb) (hDerivB : Continuous (deriv Sb))
    (hZeroB : Sb 0=stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s,0 < (Sb s).im)
    (hPhaseB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ)) 
    (hZeroA : Sa 0=stieltjesSpectralPoint u₁ v₁)
    (hOwnB : ∀ s,(DB.graph.path (Sb s).im).re < (Sb s).re ↔ 0 < s)
    (hRightB : Tendsto (fun s => (Sb s).re) atTop atTop)
    (hLeftB : Tendsto (fun s => (Sb s).re) atBot atBot)
    (T : ℝ) (hTcutA : dysonResidueRadialCutoff x u₁ v₁ P ≤ T)
    (hTcutB : dysonResidueRadialCutoff x u₂ v₂ P ≤ T) :
    ‖dysonFourOneSidedCutErrorSum x D.graph DB.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) (dysonResidueRadialCutoff x u₁ v₁ P)
        (dysonResidueRadialCutoff x u₂ v₂ P) T Sb Sa hDiffB hDerivB hDiffA hDerivA‖ ≤
      16*((10^25:ℝ)*(Real.log P)^4) := by
  have hFirst (left : Bool) := D.native_four_own_core_cut_discrepancy_finite_far_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft
    Sb hDiffB hDerivB hZeroB hUpperB hPhaseB T hTcutB left
  have hSecond (left : Bool) := DB.native_four_own_core_cut_discrepancy_finite_far_bound D k₂ k₁
    hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha
    (by simpa only [abs_sub_comm] using hShift) hObs.symm
    (by simpa only [norm_sub_rev,abs_sub_comm] using hCenters)
    Sb hDiffB hDerivB hUpperB hPhaseB hOwnB hRightB hLeftB
    Sa hDiffA hDerivA hZeroA hUpperA hPhaseA T hTcutA left
  have hFL := (hFirst true).2.1
  have hFR := (hFirst false).2.1
  have hSL := (hSecond true).2.2.2
  have hSR := (hSecond false).2.2.2
  unfold dysonFourOneSidedCutErrorSum
  rw [mul_add,mul_add,mul_add]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hFL hFR)) hSL)) hSR).trans
      (by ring_nf;exact le_rfl))

end
end AggarwalHuang
