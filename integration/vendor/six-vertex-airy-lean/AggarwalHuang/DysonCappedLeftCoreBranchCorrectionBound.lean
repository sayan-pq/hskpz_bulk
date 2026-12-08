import AggarwalHuang.DysonCappedLeftCoreCountDefectMass
import AggarwalHuang.DysonCappedOwnCoreWeightedDefectZero
import AggarwalHuang.DysonReflectedBranchCorrectionPair

/-! # The full actual reflected left core-to-far branch correction has a source bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem DysonDescentGraphPhaseData.capped_left_core_reflected_branch_correction_bound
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
    let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph
    ∀ᶠ T : ℝ in atTop,∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
      IntervalIntegrable (fun q => C.leftArc.velocity q*(H (C.leftArc.path q)*nativeReflectedSimplePoleLogDefect U (C.leftArc.path q)))
        volume (-T-1) (-r) ∧
      IntervalIntegrable (fun q => C.leftArc.conjugate.velocity q*(H (C.leftArc.conjugate.path q)*nativeReflectedSimplePoleLogDefect U (C.leftArc.conjugate.path q)))
        volume (-T-1) (-r) ∧
      IntervalIntegrable (fun p => U.velocity p*(H (U.path p)*nativeReflectedSimplePoleLogDefect C.leftArc (U.path p))) volume (-r) r ∧
      IntervalIntegrable (fun p => U.conjugate.velocity p*(H (U.conjugate.path p)*nativeReflectedSimplePoleLogDefect C.leftArc (U.conjugate.path p))) volume (-r) r ∧
      ‖nativeReflectedBranchCorrectionPair U C.leftArc H‖ ≤ 64*((8*10^25:ℝ)*(Real.log P)^4+1) := by
  intro r U H
  have hMassEvent := D.capped_left_core_count_defect_mass_bound k hBand hP A hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwnCut hLeft
  have hLT := hLeft.comp tendsto_neg_atTop_atBot
  filter_upwards [hMassEvent,hLT.eventually (eventually_lt_atBot (u-4*r)),
    hLT.eventually (eventually_le_atBot (-(A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1)))] with T hMassBound hRemote hFar
  intro G C
  change (S (-T)).re ≤ -(A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1) at hFar
  have hFar' : A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1 ≤ |(S (-T)).re| := by
    linarith only [hFar,neg_le_abs ((S (-T)).re)]
  have hCore := C.own_core_weighted_reflected_defect_integral_zero x ht hv hMass k hBand hP
    D.graph D.at_saddle D.phase S hS hSD hZero hUpper hPhase hOwnCut hX hFar' hRemote H
  have hF := hMassBound G D.graph C false
  have hC := hMassBound G D.graph C true
  have hOrder : -T-1 ≤ -r := by linarith only [C.order]
  have hFI : IntervalIntegrable (fun q => C.leftArc.velocity q*(H (C.leftArc.path q)*nativeReflectedSimplePoleLogDefect U (C.leftArc.path q))) volume (-T-1) (-r) := by
    simpa only [cappedFarSignedKernel,DysonRealCappedFarArcPair.selectArc,dysonConjugateIf,Bool.false_eq_true,if_false] using! hF.1
  have hCI : IntervalIntegrable (fun q => C.leftArc.conjugate.velocity q*(H (C.leftArc.conjugate.path q)*nativeReflectedSimplePoleLogDefect U (C.leftArc.conjugate.path q))) volume (-T-1) (-r) := hC.1
  have hFnorm : ‖C.leftArc.integral (fun z => H z*nativeReflectedSimplePoleLogDefect U z)‖ ≤ 32*((8*10^25:ℝ)*(Real.log P)^4+1) := by
    apply (intervalIntegral.norm_integral_le_integral_norm hOrder).trans
    simpa only [cappedFarSignedKernel,DysonRealCappedFarArcPair.selectArc,dysonConjugateIf,Bool.false_eq_true,if_false] using hF.2
  have hCnorm : ‖C.leftArc.conjugate.integral (fun z => H z*nativeReflectedSimplePoleLogDefect U z)‖ ≤ 32*((8*10^25:ℝ)*(Real.log P)^4+1) :=
    (intervalIntegral.norm_integral_le_integral_norm hOrder).trans hC.2
  refine ⟨hFI,hCI,hCore.1,hCore.2.2.1,?_⟩
  unfold nativeReflectedBranchCorrectionPair
  rw [hCore.2.1,hCore.2.2.2,sub_self,add_zero]
  exact (norm_sub_le _ _).trans (by linarith only [hFnorm,hCnorm])

end
end AggarwalHuang
