import AggarwalHuang.DysonRadialCoreProjection
import AggarwalHuang.DysonArcReflectedProjectionDefect

/-! # Genuine small-core reflected log defects from the source-oriented quadratic phase -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonDescentGraphPhaseData.radial_core_reflected_log_defect_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p) :
    let r := dysonResidueRadialCutoff x u v P
    ∀ U : DysonContourArc (-r) r,(∀ p ∈ Icc (-r) r,U.path p=S p) →
      ∀ z : ℂ,z ∉ U.path '' Icc (-r) r → z ∉ U.conjugate.path '' Icc (-r) r →
        ‖nativeReflectedSimplePoleLogDefect U z‖ ≤ 8*Real.pi := by
  intro r U hPath z hNo hNoConj
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv
    (by linarith only [hP] : 0 < P)).1
  have hMono := D.radial_core_strictMono_real k hBand hP S hS hZero hUpper hPhase hOwnCut
  have hProj : InjOn (fun p => (U.path p).re) (Icc (-r) r) := by
    intro p hp q hq he
    apply hMono.injOn hp hq
    simpa only [hPath p hp,hPath q hq] using he
  exact norm_nativeReflectedSimplePoleLogDefect_le_eight_pi_of_real_projection
    (by linarith only [hr]) U hProj hNo hNoConj

end
end AggarwalHuang
