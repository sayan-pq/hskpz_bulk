import AggarwalHuang.DysonResidueRadialCutoff
import AggarwalHuang.DysonSmallPhaseRadialVelocity
import AggarwalHuang.DysonResidueJumpDecomposition
import AggarwalHuang.DysonNormalizedResidueExpansion

/-! # The selected native velocity on the actual small ascent core is integrable -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_selected_small_core_weight_integrable {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (G : VerticalGraph) (left : Bool) :
    let R := dysonResidueRadialCutoff x u v P
    IntegrableOn (fun r => (if left then verticalGraphCutValue G (S r)
      else 1-verticalGraphCutValue G (S r))*deriv S r) (Icc (-R) R) volume := by
  intro R
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hR,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  let τ := fun r => if left then verticalGraphCutValue G (S r) else 1-verticalGraphCutValue G (S r)
  have hCutM := (measurable_verticalGraphCutValue G).comp hDiff.continuous.measurable
  have hτM : Measurable τ := by cases left; exact measurable_const.sub hCutM; exact hCutM
  have hC : Measurable (fun r => τ r*deriv S r) := hτM.mul (measurable_deriv S)
  have hDom (r : ℝ) (hr : r ∈ Icc (-R) R) : ‖τ r*deriv S r‖ ≤ 2 := by
    have hSq := (sq_le_sq₀ (abs_nonneg r) hR.le).mpr (abs_le.mpr hr)
    rw [sq_abs] at hSq
    have hSq' := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u v))
    have hSmall : ‖dysonSaddleHessian x u v‖*r^2/2 ≤ (P^2)⁻¹ := by
      nlinarith only [hSq',hScale]
    have hV := norm_deriv_dyson_small_radial_ascent_le_two x ht hv hMass k hBand hP
      S hDiff hVel hUpper hPhase hSmall
    have hτ : ‖τ r‖ ≤ 1 := by
      cases left
      · change ‖1-verticalGraphCutValue G (S r)‖ ≤ 1
        rw [norm_sub_rev]
        exact norm_verticalGraphCutValue_sub_one_le_one G (S r)
      · exact norm_verticalGraphCutValue_le_one G (S r)
    rw [norm_mul]
    exact (mul_le_mul hτ hV (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (by ring)
  have hConst : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Icc (-R) R) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  exact hConst.mono' hC.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hDom)

end
end AggarwalHuang
