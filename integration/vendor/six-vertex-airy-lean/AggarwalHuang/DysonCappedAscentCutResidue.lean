import AggarwalHuang.DysonGraphCutContinuity
import AggarwalHuang.DysonLogDerivativePrimitive
import AggarwalHuang.C1CurvePositiveCutIntegral
import AggarwalHuang.DysonNativeEnclosingTransfer

/-!
# The exact saddle residue on the actual capped ascent contour
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1800000

theorem dyson_capped_ascent_graph_cut_residue {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v L a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (γ : VerticalGraph) (hGraphBound : ∀ y,|(γ.path y).re| ≤ L)
    (hGraphEven : ∀ y : ℝ,(γ.path (-y)).re=(γ.path y).re)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hA : (S a).re < -L) (hB : L < (S b).re)
    (hSource : ∀ i,x i ∈ Ioo (S a).re (S b).re)
    (Γ : DysonEnclosingContour (S a).re (S b).re) (hLower : Γ.lower=Γ.upper.conjugate)
    (hIntegral : ∀ f : ℂ → ℂ,ContinuousOn f
      (verticalLinePoint (S a).re '' Icc 0 (S a).im ∪ S '' Icc a b ∪
        verticalLinePoint (S b).re '' Icc 0 (S b).im) →
      Γ.upper.integral f=((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral f+
        (c1DysonContourArc S hDiff hDeriv a b).integral f-
          ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral f) :
    Γ.integral (dysonGraphCutLogDerivative x t (dysonGraphEdge t x u v) γ)=
      ((2*(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im:ℝ):ℂ)*I := by
  let E := dysonGraphEdge t x u v
  let Φ := finiteDysonPhase t E x
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let G (z : ℂ) := (F z)⁻¹*deriv F z
  let R := dysonGraphCutLogDerivative x t E γ
  have hCont := continuousOn_dysonGraphCutLogDerivative_capped_footprint x ht hv hMass γ
    hGraphBound hA hB hSource hGraphSaddle hGraphPhase S hZero hUpper hPhase a b (S a).im (S b).im
  have hContCore : ContinuousOn R (S '' Icc a b) := hCont.mono (fun _ hz => Or.inl (Or.inr hz))
  have hCut (r : ℝ) : R (S r)=if 0 < r then G (S r) else 0 := by
    change (if (γ.path (S r).im).re < (S r).re then G (S r) else 0)=_
    simp only [dyson_radial_ascent_graph_rightCut_iff_pos x hv γ hGraphBound hGraphSaddle hGraphPhase
      S hDiff.continuous hZero hUpper hPhase hRight hLeft r]
  have hGZero : G (S 0)=0 := by
    dsimp only [G]
    rw [hZero,deriv_gaussianInverseHeat_dyson_saddle_zero x ht hv hMass,mul_zero]
  have hCoreCut := c1DysonContourArc_integral_positive_cut S hDiff hDeriv ha hb R G hCut hGZero hContCore
  have hCorePrimitive := integral_c1_upper_core_dyson_logDerivative S hDiff hDeriv hUpper hb x ht E
  rw [hZero] at hCorePrimitive
  have hLeftCut (y : ℝ) : R (verticalLinePoint (S a).re y)=0 := by
    have hLowerBound := (abs_le.mp (hGraphBound y)).1
    unfold R dysonGraphCutLogDerivative
    simp only [verticalLinePoint_im,verticalLinePoint_re]
    exact if_neg (by linarith only [hLowerBound,hA])
  have hRightCut (y : ℝ) : R (verticalLinePoint (S b).re y)=G (verticalLinePoint (S b).re y) := by
    have hUpperBound := (abs_le.mp (hGraphBound y)).2
    unfold R dysonGraphCutLogDerivative
    simp only [verticalLinePoint_im,verticalLinePoint_re]
    exact if_pos (lt_of_le_of_lt hUpperBound hB)
  have hLCap : ((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral R=0 := by
    unfold DysonContourArc.integral
    change (∫ y in 0..(S a).im,I*R (verticalLinePoint (S a).re y))=0
    simp_rw [hLeftCut,mul_zero]
    exact intervalIntegral.integral_zero
  have hRCap : ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral R=
      ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral G := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro y _
    change I*R (verticalLinePoint (S b).re y)=I*G (verticalLinePoint (S b).re y)
    rw [hRightCut]
  have hCapPrimitive := integral_vertical_right_cap_dyson_logDerivative x ht E (S b).re
    (fun i => (hSource i).2) (hUpper b).le
  have hEnd : verticalLinePoint (S b).re (S b).im=S b := Complex.re_add_im (S b)
  rw [hEnd] at hCapPrimitive
  have hUpperIntegral : Γ.upper.integral R=Φ ((S b).re:ℂ)-Φ (stieltjesSpectralPoint u v) := by
    rw [hIntegral R hCont,hLCap,hCoreCut,hCorePrimitive,hRCap,hCapPrimitive]
    ring
  have hTransform : (fun z => conj (R (conj z)))=R := by
    funext z
    dsimp only [R]
    rw [dysonGraphCutLogDerivative_conj x t E γ hGraphEven z,Complex.conj_conj]
  have hLowerIntegral : Γ.lower.integral R=conj (Γ.upper.integral R) := by
    rw [hLower,Γ.upper.integral_conjugate_eq,hTransform]
  have hImEnd := im_finiteDysonPhase_real_right_zero x t E (S b).re (fun i => (hSource i).2)
  change (Φ ((S b).re:ℂ)).im=0 at hImEnd
  have hRealEnd : conj (Φ ((S b).re:ℂ))=Φ ((S b).re:ℂ) := by
    apply Complex.ext
    · exact Complex.conj_re _
    · rw [Complex.conj_im,hImEnd,neg_zero]
  change Γ.lower.integral R-Γ.upper.integral R=_
  rw [hLowerIntegral,hUpperIntegral,map_sub,hRealEnd]
  calc
    _ = Φ (stieltjesSpectralPoint u v)-conj (Φ (stieltjesSpectralPoint u v)) := by ring
    _ = _ := Complex.sub_conj _

end

end AggarwalHuang
