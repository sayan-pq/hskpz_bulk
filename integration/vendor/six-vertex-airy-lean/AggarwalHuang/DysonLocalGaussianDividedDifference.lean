import AggarwalHuang.DysonLocalPhaseBounds
import AggarwalHuang.DysonBoundaryGlobalPhaseStrip
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The normalized analytic divided difference is uniformly small on a saddle disk -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem dyson_local_gaussian_ratio_norm_le_three {n : ℕ}
    (x : Fin n → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR : R ≤ v/400)
    (hBudget : ‖dysonSaddleHessian x u v‖*R^2 ≤ 1/10)
    {w z : ℂ} (hw : ‖w-stieltjesSpectralPoint u v‖ ≤ R)
    (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ R) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z‖ ≤ 3 := by
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  have hW := norm_finiteDysonPhase_sub_critical_le_local_square x ht hv hMass hR hw
  have hZ := norm_finiteDysonPhase_sub_critical_le_local_square x ht hv hMass hR hz
  have hRW := Complex.abs_re_le_norm (Φ w-Φ s)
  have hRZ := Complex.abs_re_le_norm (Φ z-Φ s)
  simp only [Complex.sub_re] at hRW hRZ
  have hTri := abs_sub_le (Φ w).re (Φ s).re (Φ z).re
  rw [abs_sub_comm (Φ s).re (Φ z).re] at hTri
  have hGap : (Φ w).re-(Φ z).re ≤ 1 := by
    change ‖Φ w-Φ s‖ ≤ _ at hW
    change ‖Φ z-Φ s‖ ≤ _ at hZ
    have h := (le_abs_self ((Φ w).re-(Φ z).re)).trans hTri
    nlinarith only [h,hRW,hRZ,hW,hZ,hBudget]
  rw [norm_div,norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t _
    (im_pos_of_norm_sub_saddle_le_height_fraction hv hR hw),
    norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t _
    (im_pos_of_norm_sub_saddle_le_height_fraction hv hR hz),←Real.exp_sub]
  exact (Real.exp_le_exp.mpr hGap).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

theorem norm_deriv_gaussianInverseHeat_div_le_local_linear {n : ℕ}
    (x : Fin n → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR0 : 0 ≤ R) (hR : R ≤ v/400)
    (hBudget : ‖dysonSaddleHessian x u v‖*R^2 ≤ 1/10)
    {w z : ℂ} (hw : ‖w-stieltjesSpectralPoint u v‖ ≤ R)
    (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ R) :
    ‖deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)) w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z‖ ≤
        6*‖dysonSaddleHessian x u v‖*R := by
  have hUpper := im_pos_of_norm_sub_saddle_le_height_fraction hv hR hw
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hUpper.ne'))
  have hFD := deriv_gaussianInverseHeatIntegrand_eq_mul_phaseDeriv x ht (dysonGraphEdge t x u v) w hSlit
  have hPD := (hasDerivAt_finiteDysonPhase x ht (dysonGraphEdge t x u v) w hSlit).deriv
  rw [←hPD] at hFD
  have hGauge := dyson_local_gaussian_ratio_norm_le_three x ht hv hMass hR hBudget hw hz
  rw [norm_div] at hGauge
  have hGrad := norm_deriv_finiteDysonPhase_le_local_linear x ht hv hMass hR0 hR hw
  rw [hFD,norm_div,norm_mul]
  rw [show (‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) w‖*
      ‖deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w‖)/
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z‖ =
    (‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) w‖/
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z‖)*
      ‖deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w‖ by ring]
  exact (mul_le_mul hGauge hGrad (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

theorem norm_dslope_gaussianInverseHeat_div_le_local_linear {n : ℕ}
    (x : Fin n → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR0 : 0 ≤ R) (hR : R ≤ v/400)
    (hBudget : ‖dysonSaddleHessian x u v‖*R^2 ≤ 1/10)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁-stieltjesSpectralPoint u v‖ ≤ R)
    (hz₂ : ‖z₂-stieltjesSpectralPoint u v‖ ≤ R) :
    ‖dslope (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)) z₂ z₁/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z₂‖ ≤
        6*‖dysonSaddleHessian x u v‖*R := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let L := 6*‖dysonSaddleHessian x u v‖*R
  have hUpper₂ := im_pos_of_norm_sub_saddle_le_height_fraction hv hR hz₂
  have hF₂ : F z₂ ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t
    (dysonGraphEdge t x u v) z₂ (fun i h => hUpper₂.ne' (by rw [h];simp))
  have hFPos : 0 < ‖F z₂‖ := norm_pos_iff.mpr hF₂
  have hBound (w : ℂ) (hw : w ∈ Metric.closedBall (stieltjesSpectralPoint u v) R) :
      ‖deriv F w‖ ≤ L*‖F z₂‖ := by
    have h := norm_deriv_gaussianInverseHeat_div_le_local_linear x ht hv hMass hR0 hR hBudget
      (show ‖w-stieltjesSpectralPoint u v‖ ≤ R by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw) hz₂
    change ‖deriv F w/F z₂‖ ≤ L at h
    rw [norm_div] at h
    exact (div_le_iff₀ hFPos).mp h
  by_cases hEq : z₁=z₂
  · subst z₁
    simpa only [dslope_same] using
      norm_deriv_gaussianInverseHeat_div_le_local_linear x ht hv hMass hR0 hR hBudget hz₂ hz₂
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w (_ : w ∈ Metric.closedBall (stieltjesSpectralPoint u v) R) =>
      (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) w).hasDerivAt.hasDerivWithinAt)
    hBound (convex_closedBall (stieltjesSpectralPoint u v) R)
    (show z₂ ∈ Metric.closedBall (stieltjesSpectralPoint u v) R by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz₂)
    (show z₁ ∈ Metric.closedBall (stieltjesSpectralPoint u v) R by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz₁)
  change ‖dslope F z₂ z₁/F z₂‖ ≤ L
  rw [dslope_of_ne _ hEq,slope_def_field,norm_div,norm_div]
  apply (div_le_iff₀ hFPos).mpr
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hEq))).mpr
  exact hMV

end
end AggarwalHuang
