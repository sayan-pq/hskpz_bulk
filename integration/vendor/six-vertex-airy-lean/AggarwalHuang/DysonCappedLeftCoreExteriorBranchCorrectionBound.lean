import AggarwalHuang.DysonCappedLeftCoreBranchCorrectionBound
import AggarwalHuang.DysonLeftGraphCountHolomorphic

/-! # The true exterior count has the same bounded capped left core branch correction -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem DysonDescentGraphPhaseData.capped_left_core_exterior_branch_correction_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (A : ℝ) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot) :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    ∀ᶠ T : ℝ in atTop,∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
      ∀ c : ℝ,(∀ q ∈ Icc (-T-1) (-r),(C.leftArc.path q).re<c) →
        ‖nativeReflectedBranchCorrectionPair U C.leftArc
          (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z)‖ ≤
          64*((8*10^25:ℝ)*(Real.log P)^4+1) := by
  intro r U
  let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph
  have hSource := D.capped_left_core_reflected_branch_correction_bound k hBand hP A hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwnCut hLeft
  have hLT := hLeft.comp tendsto_neg_atTop_atBot
  filter_upwards [hSource,hLT.eventually (eventually_lt_atBot (u-4*r)),
    hLT.eventually (eventually_le_atBot (-(A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1)))] with T hSource hRemote hFar
  intro G C c hExterior
  change (S (-T)).re ≤ -(A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1) at hFar
  let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
  have hFar' : A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1 ≤ |(S (-T)).re| := by
    linarith only [hFar,neg_le_abs ((S (-T)).re)]
  have hCore (F : ℂ → ℂ) := C.own_core_weighted_reflected_defect_integral_zero x ht hv hMass k hBand hP
    D.graph D.at_saddle D.phase S hS hSD hZero hUpper hPhase hOwnCut hX hFar' hRemote F
  have hQH (q : ℝ) (hq : q ∈ Icc (-T-1) (-r)) (e : Bool) :
      Q (dysonConjugateIf e (C.leftArc.path q))=H (dysonConjugateIf e (C.leftArc.path q)) := by
    apply (dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht (dysonGraphEdge t x u v) c D.graph
      D.bounded_re D.velocity_measurable D.velocity_bound _ _).symm
    · rw [D.graph_re_conjugateIf,re_dysonConjugateIf]
      exact (C.left_data q hq).2.2
    · rw [re_dysonConjugateIf]
      exact hExterior q hq
  have hUpperIntegral : C.leftArc.integral (fun z => Q z*nativeReflectedSimplePoleLogDefect U z)=
      C.leftArc.integral (fun z => H z*nativeReflectedSimplePoleLogDefect U z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (show -T-1 ≤ -r by linarith only [C.order])] at hq
    dsimp only
    rw [show Q (C.leftArc.path q)=H (C.leftArc.path q) from hQH q hq false]
  have hLowerIntegral : C.leftArc.conjugate.integral (fun z => Q z*nativeReflectedSimplePoleLogDefect U z)=
      C.leftArc.conjugate.integral (fun z => H z*nativeReflectedSimplePoleLogDefect U z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (show -T-1 ≤ -r by linarith only [C.order])] at hq
    dsimp only
    rw [show Q (C.leftArc.conjugate.path q)=H (C.leftArc.conjugate.path q) from hQH q hq true]
  have hPair : nativeReflectedBranchCorrectionPair U C.leftArc Q=
      nativeReflectedBranchCorrectionPair U C.leftArc H := by
    unfold nativeReflectedBranchCorrectionPair
    rw [hUpperIntegral,hLowerIntegral,(hCore Q).2.1,(hCore Q).2.2.2,(hCore H).2.1,(hCore H).2.2.2]
  rw [show (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z)=Q from rfl,hPair]
  exact (hSource G C).2.2.2.2

end
end AggarwalHuang
