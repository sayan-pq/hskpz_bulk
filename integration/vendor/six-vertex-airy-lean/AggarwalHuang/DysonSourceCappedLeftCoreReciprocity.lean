import AggarwalHuang.DysonSourceCappedLeftCoreCauchy
import AggarwalHuang.DysonCappedFarVelocityBound
import AggarwalHuang.DysonArcBoundedVelocityCauchy

/-! # Genuine source-bound capped reciprocity at the shared small-core endpoint -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonDescentGraphPhaseData.capped_left_core_reflected_cauchy_reciprocity
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    ∀ (T : ℝ) (GA GB : VerticalGraph) (C : DysonRealCappedFarArcPair S GA GB r T),
      (S (-T)).re<u-4*r → ∀ H : ℂ → ℂ,
        ContinuousOn H (U.path '' Icc (-r) r) →
        ContinuousOn H (C.leftArc.path '' Icc (-T-1) (-r)) →
        ContinuousOn H (U.conjugate.path '' Icc (-r) r) →
        ContinuousOn H (C.leftArc.conjugate.path '' Icc (-T-1) (-r)) →
        nativeCauchyReciprocityPair U C.leftArc H-nativeCauchyReciprocityPair U C.leftArc.conjugate H-
          nativeCauchyReciprocityPair U.conjugate C.leftArc H+nativeCauchyReciprocityPair U.conjugate C.leftArc.conjugate H=
          -nativeReflectedDividedDifferencePair U C.leftArc H := by
  intro r U T GA GB C hRemote H hHU hHV hHUS hHVS
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv
    (by linarith only [hP] : 0 < P)).1
  have hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc (-r) r),‖U.velocity q‖ ≤ B := by
    obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (-r) r)).exists_bound_of_continuousOn hSD.continuousOn
    exact ⟨B,(ae_restrict_mem measurableSet_Icc).mono (fun q hq => hB q hq)⟩
  have hVB := (C.exists_ae_velocity_bounds hS hSD).1
  have hSource := D.capped_left_core_signed_cauchy_integrable k hBand hP S hS.continuous hUpper hPhase
    T GA GB C hRemote
  exact native_reflected_cauchy_reciprocity_finite_of_ae_bounded_velocity
    (by linarith only [hr]) (by linarith only [C.order]) U C.leftArc hUB hVB H
    hHU hHV hHUS hHVS (fun e f => (hSource e f).1) (fun e f => (hSource e f).2)

end
end AggarwalHuang
