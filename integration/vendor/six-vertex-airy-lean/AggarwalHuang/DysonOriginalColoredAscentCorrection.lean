import AggarwalHuang.DysonGraphCountDistinctAscentCorrection
import AggarwalHuang.DysonColoredReflectedBranchCorrectionPair
import AggarwalHuang.DysonGraphCountDistinctAscentReciprocity
import AggarwalHuang.DysonGraphCountCauchyReciprocity

/-! # Actual colored finite GR corrections, including both reflection pairs

Only avoidance of the fixed descent graph remains as geometric input.
Crossings between the two ascent arcs, all finite Cauchy integrability,
and principal-log endpoint integrability are discharged internally.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_original_colored_distinct_ascent_correction_integrable_and_eq
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b c d : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (E E' : ℝ) (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (hGW : ∀ q ∈ Icc a b,
      (G.path (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im).re ≠
        (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).re)
    (hGZ : ∀ q ∈ Icc c d,
      (G.path (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) q).im).re ≠
        (positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) q).re) :
    let H := dysonGraphCountIntegrand x t E G
    let A := dysonGlobalAscentArc x ht hv₁ hMass₁ W hWUpper hWPhase ha hab
    let B := dysonGlobalAscentArc x ht hv₂ hMass₂ Z hZUpper hZPhase hc hcd
    IntervalIntegrable (fun r => B.velocity r*normalizedRationalGraphBranchCorrection x t E G A (B.path r)) volume c d ∧
    IntervalIntegrable (fun r => B.conjugate.velocity r*normalizedRationalGraphBranchCorrection x t E G A (B.conjugate.path r)) volume c d ∧
    IntervalIntegrable (fun q => A.velocity q*normalizedExponentialGraphBranchCorrection x t E E' G B (A.path q)) volume a b ∧
    IntervalIntegrable (fun q => A.conjugate.velocity q*normalizedExponentialGraphBranchCorrection x t E E' G B (A.conjugate.path q)) volume a b ∧
    nativeOriginalColoredBranchCorrectionPair x t E E' G A B=
      -(nativeDividedDifferencePair A B H-nativeDividedDifferencePair A B.conjugate H-
        nativeDividedDifferencePair A.conjugate B H+nativeDividedDifferencePair A.conjugate B.conjugate H)-
      ((nativeEndpointLogPair A B H+nativeEndpointLogPair B A H)-
        (nativeEndpointLogPair A B.conjugate H+nativeEndpointLogPair B.conjugate A H)-
        (nativeEndpointLogPair A.conjugate B H+nativeEndpointLogPair B A.conjugate H)+
        (nativeEndpointLogPair A.conjugate B.conjugate H+nativeEndpointLogPair B.conjugate A.conjugate H)) := by
  intro H A B
  obtain ⟨hR,hRS,hE,hES,hEq⟩ := dyson_graph_count_distinct_ascent_reflected_correction_integrable_and_eq
    x ht hv₁ hv₂ hMass₁ hMass₂ hObs W Z hWUpper hZUpper hWPhase hZPhase ha hab hc hcd
    E G hBound hVel hM hReflection hGW hGZ
  have hAU (q : ℝ) (hq : q ∈ Icc a b) : 0 < (A.path q).im := by
    have hq0 := ha.trans_le hq.1
    simpa only [A,dysonGlobalAscentArc,dysonGlobalSteepArc_path,positiveCurveExtension_of_pos W _ hq0]
      using hWUpper ⟨q,hq0⟩
  have hSepConj (z : ℂ) (h : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact h
  have hRP (r : ℝ) (hr : r ∈ Icc c d) :=
    normalizedRationalGraphBranchCorrection_eq_count x ht E G hBound hVel hM A (hGZ r hr)
  have hRSP (r : ℝ) (hr : r ∈ Icc c d) :=
    normalizedRationalGraphBranchCorrection_eq_count x ht E G hBound hVel hM A (hSepConj _ (hGZ r hr))
  have hEP (q : ℝ) (hq : q ∈ Icc a b) :=
    normalizedExponentialGraphBranchCorrection_eq_count x ht E E' G hBound hVel hM B (hGW q hq)
      (fun i he => (hAU q hq).ne' (by
        change (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) q).im=0
        rw [he,Complex.ofReal_im]))
  have hESP (q : ℝ) (hq : q ∈ Icc a b) :=
    normalizedExponentialGraphBranchCorrection_eq_count x ht E E' G hBound hVel hM B
      (hSepConj _ (hGW q hq)) (fun i he => by
        have h := congrArg Complex.im he
        change -(A.path q).im=0 at h
        linarith only [h,hAU q hq])
  refine ⟨hR.congr ?_,hRS.congr ?_,hE.congr ?_,hES.congr ?_,?_⟩
  · intro r hr
    rw [uIoc_of_le hcd] at hr
    exact congrArg (fun z => B.velocity r*z) (hRP r ⟨hr.1.le,hr.2⟩).symm
  · intro r hr
    rw [uIoc_of_le hcd] at hr
    exact congrArg (fun z => B.conjugate.velocity r*z) (hRSP r ⟨hr.1.le,hr.2⟩).symm
  · intro q hq
    rw [uIoc_of_le hab] at hq
    exact congrArg (fun z => A.velocity q*z) (hEP q ⟨hq.1.le,hq.2⟩).symm
  · intro q hq
    rw [uIoc_of_le hab] at hq
    exact congrArg (fun z => A.conjugate.velocity q*z) (hESP q ⟨hq.1.le,hq.2⟩).symm
  · rw [nativeOriginalColoredBranchCorrectionPair_eq_count_correction_pair x ht E E' G
      hBound hVel hM hReflection hab hcd A B hAU hGW hGZ]
    exact hEq

end
end AggarwalHuang
