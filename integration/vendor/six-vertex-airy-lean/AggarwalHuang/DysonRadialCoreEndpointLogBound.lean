import AggarwalHuang.DysonRadialCoreEndpointDistance
import AggarwalHuang.CoreEndpointLogBudget

/-! # Every reflected logarithm at a true core endpoint has an integrable scalar budget -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem DysonDescentGraphPhaseData.radial_core_endpoint_complex_log_bound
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
    ∀ p ∈ Ioo (-r) r,∀ (left e f : Bool),
      let p₀ := if left then -r else r
      ‖Complex.log (dysonConjugateIf e (S p)-dysonConjugateIf f (S p₀))‖ ≤
        |Real.log (|p-p₀|)|+Real.log 4+|Real.log (4*r)|+|Real.log v|+Real.log 3+Real.pi := by
  intro r p hp left e f p₀
  have hP0 : 0 < P := by linarith only [hP]
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv hP0).1
  have hδ : 0 < |p-p₀| := by
    cases left
    · change 0 < |p-r|
      exact abs_pos.mpr (sub_ne_zero.mpr hp.2.ne)
    · change 0 < |p-(-r)|
      exact abs_pos.mpr (sub_ne_zero.mpr hp.1.ne')
  have hData := D.radial_core_endpoint_distance_bounds k hBand hP S hS hZero hUpper hPhase hOwnCut p
    ⟨hp.1.le,hp.2.le⟩ left
  change |p-p₀|/4 ≤ ‖S p-S p₀‖ ∧ ‖S p-S p₀‖ ≤ 4*r ∧
    v ≤ ‖S p-conj (S p₀)‖ ∧ ‖S p-conj (S p₀)‖ ≤ 3*v at hData
  have hSame := abs_log_norm_le_endpoint_distance_budget hδ hr hData.1 hData.2.1
  have hCross := abs_log_norm_le_height_distance_budget hv hData.2.2.1 hData.2.2.2
  let B := |Real.log (|p-p₀|)|+Real.log 4+|Real.log (4*r)|+|Real.log v|+Real.log 3
  have h4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hSame' : |Real.log ‖S p-S p₀‖| ≤ B := by
    dsimp only [B]
    linarith only [hSame,abs_nonneg (Real.log v),h3]
  have hCross' : |Real.log ‖S p-conj (S p₀)‖| ≤ B := by
    dsimp only [B]
    linarith only [hCross,abs_nonneg (Real.log (|p-p₀|)),h4,abs_nonneg (Real.log (4*r))]
  have hSigned := abs_log_norm_signed_sub_le hSame' hCross' le_rfl e f
  have hLog := norm_complex_log_le_abs_real_log_norm_add_pi
    (dysonConjugateIf e (S p)-dysonConjugateIf f (S p₀))
  dsimp only [B] at hSigned
  linarith only [hSigned,hLog]

end
end AggarwalHuang
