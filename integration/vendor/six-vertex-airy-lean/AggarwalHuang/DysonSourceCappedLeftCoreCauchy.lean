import AggarwalHuang.DysonCappedLeftCoreCauchy

/-! # Source-derived Cauchy L1 at the true capped left core cutoff -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonDescentGraphPhaseData.capped_left_core_signed_cauchy_integrable
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hS : Continuous S)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    :
    let r := dysonResidueRadialCutoff x u v P
    ∀ (T : ℝ) (GA GB : VerticalGraph) (C : DysonRealCappedFarArcPair S GA GB r T),
      (S (-T)).re<u-4*r → ∀ e f : Bool,
        Integrable (fun p : ℝ × ℝ => (dysonConjugateIf e (S p.1)-dysonConjugateIf f (C.leftArc.path p.2))⁻¹)
          ((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T-1) (-r)))) ∧
        (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T-1) (-r))),
          dysonConjugateIf e (S p.1) ≠ dysonConjugateIf f (C.leftArc.path p.2)) := by
  intro r T GA GB C hRemote e f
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
  exact ⟨C.core_left_signed_cauchy_integrable x ht _ hκ hr S hS hUpper _ hPhase hRemote' e f,
    C.core_left_signed_ae_ne x _ hκ hr S hUpper _ hPhase hRemote' e f⟩

end
end AggarwalHuang
