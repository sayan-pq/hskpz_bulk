import AggarwalHuang.DysonLocalGraphCountCauchyBound
import AggarwalHuang.DysonDescentGaussianDerivativeMass

/-! # The genuine graph count transform from its local interval and remote distance -/

namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonDescentGraphPhaseData.norm_graph_count_integrand_le_of_local_interval
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v R r L lo hi : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (hR0 : 0 ≤ R) (hR : R ≤ v/400)
    (hBudget : ‖dysonSaddleHessian x u v‖*R^2 ≤ 1/10)
    (hOrder : lo ≤ hi) (hr : 0 < r)
    (hLength : (∫ y in lo..hi,‖D.graph.velocity y‖) ≤ L)
    (hLocal : ∀ y ∈ Icc lo hi,‖D.graph.path y-stieltjesSpectralPoint u v‖ ≤ R)
    {z : ℂ} (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ R)
    (hOff : (D.graph.path z.im).re ≠ z.re)
    (hLoL : r ≤ ‖D.graph.path lo-z‖) (hLoU : ‖D.graph.path lo-z‖ ≤ 100*r)
    (hHiL : r ≤ ‖D.graph.path hi-z‖) (hHiU : ‖D.graph.path hi-z‖ ≤ 100*r)
    (hGap : ∀ y ∉ Icc lo hi,4*r ≤ ‖D.graph.path y-z‖) :
    ‖dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z‖ ≤
      8*‖dysonSaddleHessian x u v‖*L+768*‖dysonSaddleHessian x u v‖*R+3/r := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let N := fun y => D.graph.velocity y*deriv F (D.graph.path y)
  let K := fun y => D.graph.velocity y*(deriv F (D.graph.path y)/(D.graph.path y-z))
  have hKI : Integrable K := D.graph.integrable_gaussian_deriv_singlePole D.bounded_re
    D.velocity_measurable D.velocity_bound (dysonStartingPolynomial x) ht (dysonGraphEdge t x u v) z hOff
  obtain ⟨hNI,hNMass⟩ := D.integrable_and_integral_norm_gaussian_deriv
  change Integrable N at hNI
  change (∫ y,‖N y‖)=4*‖F (stieltjesSpectralPoint u v)‖ at hNMass
  have hUpper := im_pos_of_norm_sub_saddle_le_height_fraction hv hR hz
  have hF : F z ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t
    (dysonGraphEdge t x u v) z (fun i h => hUpper.ne' (by rw [h];simp))
  have hFPos : 0 < ‖F z‖ := norm_pos_iff.mpr hF
  have hRatio := dyson_local_gaussian_ratio_norm_le_three x ht hv hMass hR hBudget
    (show ‖stieltjesSpectralPoint u v-stieltjesSpectralPoint u v‖ ≤ R by simpa only [sub_self,norm_zero] using hR0) hz
  change ‖F (stieltjesSpectralPoint u v)/F z‖ ≤ 3 at hRatio
  rw [norm_div] at hRatio
  have hRemotePoint (y : ℝ) (hy : y ∈ (Icc lo hi)ᶜ) : ‖K y‖ ≤ ‖N y‖/(4*r) := by
    have h := div_le_div_of_nonneg_left (norm_nonneg (N y)) (by positivity : 0 < 4*r) (hGap y hy)
    simpa only [K,N,norm_mul,norm_div,mul_div_assoc] using h
  have hRemote : ‖(∫ y in (Icc lo hi)ᶜ,K y)/F z‖ ≤ 3/r := by
    have hNorm := norm_integral_le_of_norm_le ((hNI.norm.div_const (4*r)).restrict (s := (Icc lo hi)ᶜ))
      ((ae_restrict_mem measurableSet_Icc.compl).mono hRemotePoint)
    rw [integral_div] at hNorm
    have hSub : (∫ y in (Icc lo hi)ᶜ,‖N y‖) ≤ ∫ y,‖N y‖ :=
      setIntegral_le_integral hNI.norm (ae_of_all _ fun y => norm_nonneg (N y))
    calc
      _ = ‖∫ y in (Icc lo hi)ᶜ,K y‖/‖F z‖ := norm_div _ _
      _ ≤ ((∫ y,‖N y‖)/(4*r))/‖F z‖ := div_le_div_of_nonneg_right
        (hNorm.trans (div_le_div_of_nonneg_right hSub (by positivity))) hFPos.le
      _ = (‖F (stieltjesSpectralPoint u v)‖/‖F z‖)/r := by rw [hNMass];field_simp
      _ ≤ 3/r := div_le_div_of_nonneg_right hRatio hr.le
  have hLocalBound := norm_dyson_local_graph_count_integral_le x ht hv hMass hR0 hR hBudget
    D.graph hOrder hr hLength hLocal hz hOff hLoL hLoU hHiL hHiU
  change ‖(∫ y in lo..hi,K y)/F z‖ ≤ _ at hLocalBound
  have hIcc : (∫ y in Icc lo hi,K y)=(∫ y in lo..hi,K y) := by
    rw [intervalIntegral.integral_of_le hOrder,integral_Icc_eq_integral_Ioc]
  have hSplit := (integral_add_compl (s := Icc lo hi) measurableSet_Icc hKI).symm
  rw [hIcc] at hSplit
  change ‖(F z)⁻¹*(∫ y,K y)‖ ≤ _
  rw [←div_eq_inv_mul, hSplit,add_div]
  exact (norm_add_le _ _).trans (add_le_add hLocalBound hRemote)

end
end AggarwalHuang
