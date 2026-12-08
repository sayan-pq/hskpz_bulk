import AggarwalHuang.DysonNativeOneSidedFarCrossExpansion

/-! # The true finite mixed matrix with principal terms and all local cut errors

The centre remains the original mixed kernel.  Each of the other eight cells
uses its actual far arm and retains the other point's two graph cuts.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

def dysonMixedNinePrincipalCutKernel {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cR cL : ℝ) (i j : Fin 3) : ℂ → ℂ → ℂ :=
  if (i,j)=(1,1) then dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL
  else dysonOneSidedFarCrossExpansion x GA GB t a b (dysonMixedNineFarFirst i) (dysonMixedNineFarLeft i j)

theorem DysonCappedCombinedCovarianceData.mixed_radial_nine_principal_cut_expansion {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL ra rb T : ℝ}
    {Sb Sa : ℝ → ℂ} {hDb : Differentiable ℝ Sb} {hDCb : Continuous (deriv Sb)}
    {hDa : Differentiable ℝ Sa} {hDCa : Continuous (deriv Sa)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T Sb Sa hDb hDCb hDa hDCa)
    (Cb : DysonRealCappedFarArcPair Sb GB GA rb T) (Ca : DysonRealCappedFarArcPair Sa GA GB ra T)
    (ht : 0 < t) (hra : 0 ≤ ra) (hrb : 0 ≤ rb)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (hUpperb : ∀ p,0 < (Sb p).im) (hUppera : ∀ q,0 < (Sa q).im)
    (hLinesb : ∀ p ∈ Icc (-T) T,cL < (Sb p).re ∧ (Sb p).re < cR)
    (hLinesa : ∀ q ∈ Icc (-T) T,cL < (Sa q).re ∧ (Sa q).re < cR) :
    let U := dysonRadialThreeBlocks Sb hDb hDCb rb T
    let V := dysonRadialThreeBlocks Sa hDa hDCa ra T
    let F := dysonMixedNinePrincipalCutKernel x GA GB t a b cR cL
    (∀ (e f : Bool) (i j : Fin 3),Integrable (dysonNativeProductKernel
      (if e then (U i).conjugate else U i) (if f then (V j).conjugate else V j) (F i j))
        ((threePieceIntervalMeasure (-T) (-rb) rb T i).prod (threePieceIntervalMeasure (-T) (-ra) ra T j))) ∧
    nativeFourReflectedDoubleIntegral (c1DysonContourArc Sb hDb hDCb (-T) T)
      (c1DysonContourArc Sa hDa hDCa (-T) T)
      (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)=
      ∑ ij : Fin 3×Fin 3,nativeFourReflectedDoubleIntegral (U ij.1) (V ij.2) (F ij.1 ij.2) := by
  intro U V F
  have hOriginal := C.mixed_radial_core_eq_four_nine hra hrb Ca.order Cb.order
  have hFar (i j : Fin 3) (h : (i,j) ≠ (1,1)) := C.radial_nine_far_cell_cross_expansion Cb Ca
    ht hra hrb hEvenA hEvenB hUpperb hUppera hLinesb hLinesa i j h
  have hCell (i j : Fin 3) :
      (∀ e f : Bool,Integrable (dysonNativeProductKernel
        (if e then (U i).conjugate else U i) (if f then (V j).conjugate else V j) (F i j))
          ((threePieceIntervalMeasure (-T) (-rb) rb T i).prod (threePieceIntervalMeasure (-T) (-ra) ra T j))) ∧
      nativeFourReflectedDoubleIntegral (U i) (V j) (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)=
        nativeFourReflectedDoubleIntegral (U i) (V j) (F i j) := by
    by_cases h : (i,j)=(1,1)
    · simp only [F,dysonMixedNinePrincipalCutKernel,h,if_true]
      exact ⟨fun e f => hOriginal.1 e f i j,trivial⟩
    · simpa only [F,dysonMixedNinePrincipalCutKernel,h,if_false] using hFar i j h
  refine ⟨fun e f i j => (hCell i j).1 e f,?_⟩
  calc
    _ = ∑ ij : Fin 3×Fin 3,nativeFourReflectedDoubleIntegral (U ij.1) (V ij.2)
        (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL) := hOriginal.2
    _ = _ := Finset.sum_congr rfl (fun ij _ => (hCell ij.1 ij.2).2)

end
end AggarwalHuang
