import AggarwalHuang.HolomorphicJointDividedDifference
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # A bounded logarithmic primitive for a near-identity Cauchy difference -/
namespace AggarwalHuang
open Complex Set Metric Filter
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_dslope_sub_one_le_of_deriv_close_on_convex
    {F : ℂ → ℂ} {S : Set ℂ} (hConvex : Convex ℝ S)
    (hDiff : ∀ z ∈ S,DifferentiableAt ℂ F z)
    (hClose : ∀ z ∈ S,‖deriv F z-1‖ ≤ (1/4:ℝ))
    {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S) : ‖dslope F u v-1‖ ≤ (1/4:ℝ) := by
  by_cases h : v=u
  · rw [h,dslope_same]
    exact hClose u hu
  · have hD (z : ℂ) (hz : z ∈ S) :
        HasDerivWithinAt (fun w : ℂ => F w-w) (deriv F z-1) S z :=
      ((hDiff z hz).hasDerivAt.sub (hasDerivAt_id z)).hasDerivWithinAt
    have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hClose hConvex hu hv
    rw [dslope_of_ne _ h,slope_def_field]
    have hEq : (F v-F u)/(v-u)-1=((F v-v)-(F u-u))/(v-u) := by
      field_simp [sub_ne_zero.mpr h]
      ring
    rw [hEq,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mpr hM

theorem norm_log_dslope_le_of_deriv_close_on_convex
    {F : ℂ → ℂ} {S : Set ℂ} (hConvex : Convex ℝ S)
    (hDiff : ∀ z ∈ S,DifferentiableAt ℂ F z)
    (hClose : ∀ z ∈ S,‖deriv F z-1‖ ≤ (1/4:ℝ))
    {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S) : ‖Complex.log (dslope F u v)‖ ≤ (3/8:ℝ) := by
  have h := norm_dslope_sub_one_le_of_deriv_close_on_convex hConvex hDiff hClose hu hv
  have hLog := Complex.norm_log_one_add_half_le_self (z:=dslope F u v-1)
    (h.trans (by norm_num))
  rw [add_sub_cancel] at hLog
  exact hLog.trans (by linarith only [h])

theorem hasDerivAt_log_dslope_cauchy_difference
    {F : ℂ → ℂ} {S : Set ℂ} (hConvex : Convex ℝ S)
    (hDiff : ∀ z ∈ S,DifferentiableAt ℂ F z)
    (hClose : ∀ z ∈ S,‖deriv F z-1‖ ≤ (1/4:ℝ))
    {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S) (hvu : v ≠ u) :
    HasDerivAt (fun z : ℂ => Complex.log (dslope F u z))
      (deriv F v/(F v-F u)-(v-u)⁻¹) v := by
  have hNear := norm_dslope_sub_one_le_of_deriv_close_on_convex hConvex hDiff hClose hu hv
  have hSlit : dslope F u v ∈ Complex.slitPlane := by
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one
      (hNear.trans_lt (by norm_num : (1/4:ℝ)<1))
  have hDDNZ := Complex.slitPlane_ne_zero hSlit
  have hImage : F v-F u ≠ 0 := by
    have hMul := sub_smul_dslope F u v
    simp only [smul_eq_mul] at hMul
    rw [←hMul]
    exact mul_ne_zero (sub_ne_zero.mpr hvu) hDDNZ
  have hQ := ((hDiff v hv).hasDerivAt.sub_const (F u)).div
    ((hasDerivAt_id v).sub_const u) (sub_ne_zero.mpr hvu)
  have hQSlit : (F v-F u)/(v-u) ∈ Complex.slitPlane := by
    simpa only [dslope_of_ne _ hvu,slope_def_field] using hSlit
  have hL := (Complex.hasDerivAt_log hQSlit).comp v hQ
  have hCoeff : ((F v-F u)/(v-u))⁻¹*
      ((deriv F v*(v-u)-(F v-F u)*1)/(v-u)^2)=deriv F v/(F v-F u)-(v-u)⁻¹ := by
    field_simp [hImage,sub_ne_zero.mpr hvu]
  have hL' : HasDerivAt (fun z : ℂ => Complex.log ((F z-F u)/(z-u)))
      (deriv F v/(F v-F u)-(v-u)⁻¹) v := by
    convert hL using 1
    simpa only [id_eq] using hCoeff.symm
  apply hL'.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne.mem_nhds hvu : {z : ℂ | z ≠ u} ∈ nhds v)] with z hz
  rw [dslope_of_ne _ hz,slope_def_field]

end
end AggarwalHuang
