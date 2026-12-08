import AggarwalHuang.DysonSourceFourOneSidedCutErrorBound
import AggarwalHuang.DysonNativeFourKernelPerturbation

/-! # The four actual one-sided rows reduce to explicit own-cut principal rows

Only the named own-cut principal sum remains quantitative.  The error is the
original normalized covariance error, with its second graph/color order kept.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

def dysonFourOneSidedIntegralSum (Sb Sa : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (hDerivB : Continuous (deriv Sb)) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (ra rb T : ℝ) (F : Bool → Bool → ℂ → ℂ → ℂ) : ℂ :=
  let U₀ := c1DysonContourArc Sb hDiffB hDerivB (-rb) rb
  let V₀ := c1DysonContourArc Sa hDiffA hDerivA (-ra) ra
  let UL := c1DysonContourArc Sb hDiffB hDerivB (-T) (-rb)
  let UR := c1DysonContourArc Sb hDiffB hDerivB rb T
  let VL := c1DysonContourArc Sa hDiffA hDerivA (-T) (-ra)
  let VR := c1DysonContourArc Sa hDiffA hDerivA ra T
  nativeFourReflectedDoubleIntegral UL V₀ (F true true)+
    nativeFourReflectedDoubleIntegral UR V₀ (F true false)+nativeFourReflectedDoubleIntegral U₀ VL (F false true)+
    nativeFourReflectedDoubleIntegral U₀ VR (F false false)

theorem dyson_source_four_one_sided_own_cut_assembly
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
    (hLinesA : ∀ p ∈ Icc (-T) T,cL < (Sa p).re ∧ (Sa p).re < cR) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let Original := dysonFourOneSidedIntegralSum Sb Sa hDiffB hDerivB hDiffA hDerivA ra rb T
      (fun _ _ => dysonCovarianceCombinedCrossOuterKernel x D.graph DB.graph t
        (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR cL)
    let Principal := dysonFourOneSidedIntegralSum Sb Sa hDiffB hDerivB hDiffA hDerivA ra rb T
      (dysonOneSidedFarOwnCutCrossExpansion x D.graph DB.graph t
        (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂))
    dysonCovarianceOuterPrefactor t*Original=dysonCovarianceOuterPrefactor t*Principal+
      dysonFourOneSidedCutErrorSum x D.graph DB.graph t (dysonGraphEdge t x u₁ v₁)
        (dysonGraphEdge t x u₂ v₂) ra rb T Sb Sa hDiffB hDerivB hDiffA hDerivA ∧
    ‖dysonCovarianceOuterPrefactor t*Original-dysonCovarianceOuterPrefactor t*Principal‖ ≤
      16*((10^25:ℝ)*(Real.log P)^4) := by
  intro ra rb Original Principal
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let F₀ := dysonCovarianceCombinedCrossOuterKernel x D.graph DB.graph t a b cR cL
  let F := dysonOneSidedFarCrossExpansion x D.graph DB.graph t a b
  let G := dysonOneSidedFarOwnCutCrossExpansion x D.graph DB.graph t a b
  let E := dysonOneSidedFarCoreCutDiscrepancy x D.graph DB.graph t a b
  have hP0 : 0 < P := by linarith only [hP]
  have hra := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  have hrb := (dysonResidueRadialCutoff_properties x u₂ hv₂ hP0).1
  have hEvenA (y : ℝ) : (D.graph.path (-y)).re=(D.graph.path y).re := by rw [D.reflection,Complex.conj_re]
  have hEvenB (y : ℝ) : (DB.graph.path (-y)).re=(DB.graph.path y).re := by rw [DB.reflection,Complex.conj_re]
  have hFar (i j : Fin 3) (h : (i,j) ≠ (1,1)) := C.radial_nine_far_cell_cross_expansion Cb Ca
    ht hra.le hrb.le hEvenA hEvenB hUpperB hUpperA hLinesB hLinesA i j h
  have hErrorFirst (left : Bool) := D.native_four_own_core_cut_discrepancy_finite_far_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Sb hDiffB hDerivB hZeroB hUpperB hPhaseB T hTcutB left
  have hErrorSecond (left : Bool) := DB.native_four_own_core_cut_discrepancy_finite_far_bound D k₂ k₁
    hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha
    (by simpa only [abs_sub_comm] using hShift) hObs.symm
    (by simpa only [norm_sub_rev,abs_sub_comm] using hCenters)
    Sb hDiffB hDerivB hUpperB hPhaseB hOwnB hRightB hLeftB
    Sa hDiffA hDerivA hZeroA hUpperA hPhaseA T hTcutA left
  have hFirst (left : Bool) :
      let l := if left then -T else rb
      let r := if left then -rb else T
      let U := c1DysonContourArc Sb hDiffB hDerivB l r
      let V := c1DysonContourArc Sa hDiffA hDerivA (-ra) ra
      nativeFourReflectedDoubleIntegral U V F₀=
        nativeFourReflectedDoubleIntegral U V (G true left)+nativeFourReflectedDoubleIntegral U V (E true) := by
    intro l r U V
    have hOrder : l ≤ r := by
      cases left
      · exact hTcutB
      · exact neg_le_neg hTcutB
    have hOrig : (∀ e f : Bool,Integrable (dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) (F true left))
        ((volume.restrict (Ioc l r)).prod (volume.restrict (Ioc (-ra) ra)))) ∧
        nativeFourReflectedDoubleIntegral U V F₀=nativeFourReflectedDoubleIntegral U V (F true left) := by
      cases left
      · simpa only [U,V,l,r,F,F₀,a,b,dysonRadialThreeBlocks,dysonMixedNineFarFirst,dysonMixedNineFarLeft,
          threePieceIntervalMeasure,threePieceIntervalLower,threePieceIntervalUpper,Fin.reduceFinMk,↓reduceIte,ne_eq,decide_true,decide_false]
          using! hFar 2 1 (by decide)
      · simpa only [U,V,l,r,F,F₀,a,b,dysonRadialThreeBlocks,dysonMixedNineFarFirst,dysonMixedNineFarLeft,
          threePieceIntervalMeasure,threePieceIntervalLower,threePieceIntervalUpper,Fin.reduceFinMk,↓reduceIte,ne_eq,decide_true,decide_false]
          using! hFar 0 1 (by decide)
    have hStep := U.four_reflected_kernel_eq_add_of_integrable_error V hOrder (neg_le_self hra.le)
      (F true left) (G true left) (E true)
      (dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy x D.graph DB.graph t a b true left)
      hOrig.1 (hErrorFirst left).1
    exact hOrig.2.trans hStep.2
  have hSecond (left : Bool) :
      let l := if left then -T else ra
      let r := if left then -ra else T
      let U := c1DysonContourArc Sb hDiffB hDerivB (-rb) rb
      let V := c1DysonContourArc Sa hDiffA hDerivA l r
      nativeFourReflectedDoubleIntegral U V F₀=
        nativeFourReflectedDoubleIntegral U V (G false left)+nativeFourReflectedDoubleIntegral U V (E false) := by
    intro l r U V
    have hOrder : l ≤ r := by
      cases left
      · exact hTcutA
      · exact neg_le_neg hTcutA
    have hOrig : (∀ e f : Bool,Integrable (dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) (F false left))
        ((volume.restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc l r)))) ∧
        nativeFourReflectedDoubleIntegral U V F₀=nativeFourReflectedDoubleIntegral U V (F false left) := by
      cases left
      · simpa only [U,V,l,r,F,F₀,a,b,dysonRadialThreeBlocks,dysonMixedNineFarFirst,dysonMixedNineFarLeft,
          threePieceIntervalMeasure,threePieceIntervalLower,threePieceIntervalUpper,Fin.reduceFinMk,↓reduceIte,ne_eq,decide_true,decide_false]
          using! hFar 1 2 (by decide)
      · simpa only [U,V,l,r,F,F₀,a,b,dysonRadialThreeBlocks,dysonMixedNineFarFirst,dysonMixedNineFarLeft,
          threePieceIntervalMeasure,threePieceIntervalLower,threePieceIntervalUpper,Fin.reduceFinMk,↓reduceIte,ne_eq,decide_true,decide_false]
          using! hFar 1 0 (by decide)
    have hStep := U.four_reflected_kernel_eq_add_of_integrable_error V (neg_le_self hrb.le) hOrder
      (F false left) (G false left) (E false)
      (dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy x D.graph DB.graph t a b false left)
      hOrig.1 (hErrorSecond left).2.2.1
    exact hOrig.2.trans hStep.2
  have hFL := hFirst true
  have hFR := hFirst false
  have hSL := hSecond true
  have hSR := hSecond false
  dsimp only [nativeFourReflectedDoubleIntegral,DysonContourArc.integral,c1DysonContourArc,
    DysonContourArc.conjugate,F₀,G,E,a,b] at hFL hFR hSL hSR
  simp only [Bool.false_eq_true,↓reduceIte] at hFL hFR hSL hSR
  have hExact : dysonCovarianceOuterPrefactor t*Original=dysonCovarianceOuterPrefactor t*Principal+
      dysonFourOneSidedCutErrorSum x D.graph DB.graph t a b ra rb T Sb Sa hDiffB hDerivB hDiffA hDerivA := by
    dsimp only [Original,Principal,dysonFourOneSidedIntegralSum,dysonFourOneSidedCutErrorSum,
      nativeFourReflectedDoubleIntegral,DysonContourArc.integral,c1DysonContourArc,DysonContourArc.conjugate,a,b]
    linear_combination dysonCovarianceOuterPrefactor t*hFL+dysonCovarianceOuterPrefactor t*hFR+
      dysonCovarianceOuterPrefactor t*hSL+dysonCovarianceOuterPrefactor t*hSR
  refine ⟨hExact,?_⟩
  rw [hExact,add_sub_cancel_left]
  exact dyson_source_four_one_sided_cut_error_sum_bound D DB k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft
    Sb hDiffB hDerivB hZeroB hUpperB hPhaseB hZeroA hOwnB hRightB hLeftB T hTcutA hTcutB

end
end AggarwalHuang
