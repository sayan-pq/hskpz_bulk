import AggarwalHuang.DysonCappedLeftCoreCauchy
import AggarwalHuang.DysonRadialCoreReflectedLogDefectBound

/-! # Actual small-core reflected defects are uniformly bounded along the capped left arm -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem DysonDescentGraphPhaseData.capped_left_core_reflected_defect_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p) :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    ∀ (T : ℝ) (GA GB : VerticalGraph) (C : DysonRealCappedFarArcPair S GA GB r T),
      (S (-T)).re<u-4*r → ∀ q ∈ Icc (-T-1) (-r),q < -r → ∀ e : Bool,
        ‖nativeReflectedSimplePoleLogDefect U (dysonConjugateIf e (C.leftArc.path q))‖ ≤ 8*Real.pi := by
  intro r U T GA GB C hRemote q hq hqLt e
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv
    (by linarith only [hP] : 0 < P)).1
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hRemote' (p : ℝ) (hp : p ∈ Icc (-r) r) : (S (-T)).re<(S p).re := by
    have hPoint := (D.radial_core_vertical_count_point_bound (c := (S p).re+1)
      k hBand hP S hUpper hPhase (abs_le.mpr hp) (lt_add_one _)).1
    have hRe := (Complex.abs_re_le_norm (S p-stieltjesSpectralPoint u v)).trans hPoint
    simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hRe
    linarith only [hRemote,(abs_le.mp hRe).1,hr]
  have hNo (f : Bool) (p : ℝ) (hp : p ∈ Icc (-r) r) :
      dysonConjugateIf f (S p) ≠ dysonConjugateIf e (C.leftArc.path q) :=
    C.core_left_signed_ne_before_cutoff x _ hκ hr S hUpper _ hPhase hRemote' f e p hp q hq hqLt
  apply D.radial_core_reflected_log_defect_bound k hBand hP S hS.continuous hZero hUpper hPhase hOwnCut U
    (fun _ _ => rfl)
  · rintro ⟨p,hp,he⟩
    exact hNo false p hp he
  · rintro ⟨p,hp,he⟩
    exact hNo true p hp he

end
end AggarwalHuang
