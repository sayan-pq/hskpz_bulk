module

public import HalfSpaceKPZ.Polymer.GammaLogScaling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Log-gamma walk scaling with a fixed shape offset -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_log_shift_mul_atTop (c : ℝ) :
    Tendsto (fun r : ℝ ↦ r * (log (r+c) - log r)) atTop (𝓝 c) := by
  have hd : Tendsto (fun r : ℝ ↦ c/r) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have hx : Tendsto (fun r : ℝ ↦ 1+c/r) atTop (𝓝 1) := by
    simpa only [add_zero] using hd.const_add (1 : ℝ)
  have hsmall : Tendsto (fun r : ℝ ↦ c^2 / (r*(1+c/r))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun r : ℝ ↦ r*(1+c/r)) atTop atTop :=
      tendsto_id.atTop_mul_pos one_pos hx
    exact hprod.const_div_atTop _
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hsmall)
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with r hr
  have hr₀ : 0 < r := (le_max_left _ _).trans_lt hr
  have hplus : 0 < r+c := by linarith [(le_max_right 0 (-c)).trans_lt hr]
  have hdiv : (r+c)/r = 1+c/r := by rw [add_div,div_self hr₀.ne']
  have hpos : 0 < 1+c/r := hdiv ▸ div_pos hplus hr₀
  have h := mul_le_mul_of_nonneg_left (log_sub_linear_abs_le hpos) hr₀.le
  rw [add_sub_cancel_left] at h
  rw [Real.dist_eq, ← log_div hplus.ne' hr₀.ne',hdiv]
  have he : r * (log (1+c/r)) - c = r * (log (1+c/r)-c/r) := by
    field_simp
  rw [he,abs_mul,abs_of_nonneg hr₀.le]
  exact h.trans_eq (by field_simp)

theorem tendsto_pos_div_offset_atTop (c : ℝ) :
    Tendsto (fun r : ℝ ↦ r/(r+c)) atTop (𝓝 1) := by
  have hd : Tendsto (fun r : ℝ ↦ c/r) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have h : Tendsto (fun r : ℝ ↦ (1 : ℝ)/(1+c/r)) atTop (𝓝 1) := by
    have hx : Tendsto (fun r : ℝ ↦ 1+c/r) atTop (𝓝 1) := by
      simpa only [add_zero] using hd.const_add (1 : ℝ)
    have hc : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hh := hc.div hx one_ne_zero
    change Tendsto (fun r : ℝ ↦ 1/(1+c/r)) atTop (𝓝 (1/1 : ℝ)) at hh
    simpa only [div_one] using hh
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with r hr
  have hr₀ : 0 < r := (le_max_left _ _).trans_lt hr
  have hplus : 0 < r+c := by linarith [(le_max_right 0 (-c)).trans_lt hr]
  field_simp

/-- The mean for shape `r+c` after subtracting `log r` has first-order
coefficient `c-1/2`. -/
theorem tendsto_gamma_log_shifted_shape_mean (c : ℝ) :
    Tendsto (fun r : ℝ ↦ r * ((∫ x : ℝ, log x ∂gammaMeasure (r+c) 1) - log r))
      atTop (𝓝 (c-1/2)) := by
  have hs : Tendsto (fun r : ℝ ↦ r+c) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hm := (tendsto_gamma_log_relative_mean.comp hs)
  have h := (tendsto_log_shift_mul_atTop c).add ((tendsto_pos_div_offset_atTop c).mul hm)
  have h' : Tendsto (fun r : ℝ ↦ r * (log (r+c)-log r) + (r/(r+c)) *
      ((r+c) * ∫ x : ℝ, log (x/(r+c)) ∂gammaMeasure (r+c) 1)) atTop (𝓝 (c-1/2)) := by
    simpa only [Function.comp_def,one_mul,sub_eq_add_neg,neg_div] using h
  refine h'.congr' ?_
  filter_upwards [hs.eventually_ge_atTop (4 : ℝ)] with r hr
  let a := r+c
  change 4 ≤ a at hr
  have h₀ : 0 < a := by linarith
  let _ := isProbabilityMeasure_gammaMeasure h₀ zero_lt_one
  have hi := (integral_gamma_log_relative_drift_bound hr).1
  have he : (fun x : ℝ ↦ log x) =ᵐ[gammaMeasure a 1] fun x ↦ log (x/a)+log a := by
    filter_upwards [gammaMeasure_ae_pos a] with x hx
    rw [log_div hx.ne' h₀.ne',sub_add_cancel]
  have he' : (∫ x : ℝ, log x ∂gammaMeasure a 1) =
      (∫ x : ℝ, log (x/a) ∂gammaMeasure a 1) + log a := by
    rw [integral_congr_ae he,integral_add hi (integrable_const _),integral_const,
      probReal_univ,one_smul]
  change r * (log a-log r) + r/a*(a * ∫ x : ℝ, log (x/a) ∂gammaMeasure a 1) =
    r * ((∫ x : ℝ, log x ∂gammaMeasure a 1) - log r)
  rw [he']
  field_simp
  ring

end HalfSpaceKPZ.Polymer
