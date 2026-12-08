import AggarwalHuang.DysonSourceFourOneSidedOwnCutAssembly
import AggarwalHuang.DysonSourceCombinedCrossIntrinsicCoreBound

/-! # A precise source-only target for the five central mixed covariance cells
+
+The center and every original cut error are discharged internally.  The
+right-hand side names the remaining finite, correctly colored own-cut sum;
+this theorem does not assert a bound for that sum.
+-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2800000

theorem dyson_source_five_central_mixed_cells_bound_by_own_principal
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
    (hTcutB : dysonResidueRadialCutoff x u₂ v₂ P ≤ T)
    (cR cL : ℝ)
    (C : DysonCappedCombinedCovarianceData x D.graph DB.graph t
      (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR cL T Sb Sa hDiffB hDerivB hDiffA hDerivA)
    (Cb : DysonRealCappedFarArcPair Sb DB.graph D.graph (dysonResidueRadialCutoff x u₂ v₂ P) T)
    (Ca : DysonRealCappedFarArcPair Sa D.graph DB.graph (dysonResidueRadialCutoff x u₁ v₁ P) T)
    (hLinesB : ∀ p ∈ Icc (-T) T,cL < (Sb p).re ∧ (Sb p).re < cR)
    (hLinesA : ∀ p ∈ Icc (-T) T,cL < (Sa p).re ∧ (Sa p).re < cR)
    (u₀ v₀ : ℝ) (hv₀ : 0 < v₀) (hMass₀ : dysonHeightMass x u₀ v₀=t⁻¹) (k₀ : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u₀ v₀) x (stieltjesSpectralPoint u₀ v₀)).im=
      Real.pi*((k₀:ℝ)+1/2))
    (hWindowA : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₀ v₀| ≤ 1/(24*P^4))
    (hWindowB : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₀ v₀| ≤ 1/(24*P^4))
    (hExactShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (hR : 3*P < cR) (hL : cL < -(3*P)) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let F := dysonCovarianceCombinedCrossOuterKernel x D.graph DB.graph t
      (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR cL
    let Center := nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDiffB hDerivB (-rb) rb)
      (c1DysonContourArc Sa hDiffA hDerivA (-ra) ra) F
    let Original := dysonFourOneSidedIntegralSum Sb Sa hDiffB hDerivB hDiffA hDerivA ra rb T (fun _ _ => F)
    let Principal := dysonFourOneSidedIntegralSum Sb Sa hDiffB hDerivB hDiffA hDerivA ra rb T
      (dysonOneSidedFarOwnCutCrossExpansion x D.graph DB.graph t
        (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂))
    ‖dysonCovarianceOuterPrefactor t*(Center+Original)‖ ≤
      ‖dysonCovarianceOuterPrefactor t*Principal‖+(10^27:ℝ)*(Real.log P)^4 := by
  intro ra rb F Center Original Principal
  have hCenter := dyson_halfPhase_window_combined_cross_intrinsic_core_integrable_bound x ht hv₀ hMass₀ k₀ hHalf
    hv₁ hv₂ hMass₁ hMass₂ rfl rfl hP hN hT hInv hA hAP hX hWindowA hWindowB
    (by simpa only [abs_sub_comm] using hExactShift) D DB Sb Sa hDiffB hDiffA hDerivB hDerivA
    hUpperB hUpperA hPhaseB hPhaseA ha hb hR hL
  have hCB : ‖dysonCovarianceOuterPrefactor t*Center‖ ≤ (2*10^24:ℝ)*(Real.log P)^3 := by
    convert hCenter.2 using 1
    norm_num
  have hAssembly := dyson_source_four_one_sided_own_cut_assembly D DB k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft
    Sb hDiffB hDerivB hZeroB hUpperB hPhaseB hZeroA hOwnB hRightB hLeftB T hTcutA hTcutB
    cR cL C Cb Ca hLinesB hLinesA
  have hError : ‖dysonCovarianceOuterPrefactor t*Original-dysonCovarianceOuterPrefactor t*Principal‖ ≤
      16*((10^25:ℝ)*(Real.log P)^4) := hAssembly.2
  have hAlgebra : dysonCovarianceOuterPrefactor t*(Center+Original)=
      dysonCovarianceOuterPrefactor t*Center+dysonCovarianceOuterPrefactor t*Principal+
        (dysonCovarianceOuterPrefactor t*Original-dysonCovarianceOuterPrefactor t*Principal) := by ring
  rw [hAlgebra]
  have hTri : ‖dysonCovarianceOuterPrefactor t*Center+dysonCovarianceOuterPrefactor t*Principal+
      (dysonCovarianceOuterPrefactor t*Original-dysonCovarianceOuterPrefactor t*Principal)‖ ≤
      ‖dysonCovarianceOuterPrefactor t*Center‖+‖dysonCovarianceOuterPrefactor t*Principal‖+
        ‖dysonCovarianceOuterPrefactor t*Original-dysonCovarianceOuterPrefactor t*Principal‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le (by linarith only [hP] : 0 < P)).mpr
    (by linarith only [hP,Real.exp_one_lt_d9])
  have hPow : (Real.log P)^3 ≤ (Real.log P)^4 := by
    have hh := mul_le_mul_of_nonneg_left hLog (pow_nonneg (zero_le_one.trans hLog) 3)
    simpa only [mul_one,←pow_succ] using hh
  exact hTri.trans (by nlinarith only [hCB,hError,hPow,pow_nonneg (zero_le_one.trans hLog) 4])

end
end AggarwalHuang
