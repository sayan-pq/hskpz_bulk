import AggarwalHuang.DysonContourArcs
import AggarwalHuang.VerticalContourDoublePole

/-!
# Pole integrals along a graph over the vertical coordinate
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

structure VerticalGraph where
  path : ℝ → ℂ
  velocity : ℝ → ℂ
  continuous_path : Continuous path
  im_path : ∀ a, (path a).im = a
  hasDerivWithinAt_path : ∀ a, HasDerivWithinAt path (velocity a) (Ioi a) a
  intervalIntegrable_velocity : ∀ a b, IntervalIntegrable velocity volume a b

def VerticalGraph.arc (γ : VerticalGraph) (a b : ℝ) : DysonContourArc a b where
  path := γ.path
  velocity := γ.velocity
  continuousOn_path := γ.continuous_path.continuousOn
  hasDerivWithinAt_path := fun a _ => γ.hasDerivWithinAt_path a
  intervalIntegrable_velocity := γ.intervalIntegrable_velocity a b

theorem VerticalGraph.path_ne {γ : VerticalGraph} {z : ℂ}
    (hz : (γ.path z.im).re ≠ z.re) (a : ℝ) : γ.path a ≠ z := by
  intro he
  have h := congrArg Complex.im he
  rw [γ.im_path] at h
  subst a
  exact hz (congrArg Complex.re he)

theorem VerticalGraph.rotated_slit_lower (γ : VerticalGraph) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) {a : ℝ} (ha : a ≤ z.im) :
    I*(γ.path a-z) ∈ Complex.slitPlane := by
  rcases ha.eq_or_lt with he | hlt
  · subst a
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa [Complex.mul_im,Complex.sub_re,Complex.sub_im,γ.im_path] using sub_ne_zero.mpr hz
  · apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [Complex.mul_re,Complex.sub_im,γ.im_path] using sub_pos.mpr hlt

theorem VerticalGraph.rotated_slit_upper (γ : VerticalGraph) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) {a : ℝ} (ha : z.im ≤ a) :
    (-I)*(γ.path a-z) ∈ Complex.slitPlane := by
  rcases ha.eq_or_lt with he | hlt
  · subst a
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa [Complex.mul_im,Complex.sub_re,Complex.sub_im,γ.im_path] using
      neg_ne_zero.mpr (sub_ne_zero.mpr hz)
  · apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [Complex.mul_re,Complex.sub_im,γ.im_path] using sub_pos.mpr hlt

theorem VerticalGraph.integral_inv_eq_logs (γ : VerticalGraph) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) {lo hi : ℝ} (hlo : lo ≤ z.im) (hhi : z.im ≤ hi) :
    (∫ a in lo..hi, γ.velocity a*(γ.path a-z)⁻¹) =
      Complex.log (I*(γ.path z.im-z))-Complex.log (I*(γ.path lo-z))+
      (Complex.log ((-I)*(γ.path hi-z))-Complex.log ((-I)*(γ.path z.im-z))) := by
  have hCont : Continuous (fun a => (γ.path a-z)⁻¹) :=
    (γ.continuous_path.sub continuous_const).inv₀ (fun a => sub_ne_zero.mpr (γ.path_ne hz a))
  have hInt (a b : ℝ) (hab : a ≤ b) :
      IntervalIntegrable (fun a => γ.velocity a*(γ.path a-z)⁻¹) volume a b := by
    have hV : IntegrableOn γ.velocity (Icc a b) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp
        (γ.intervalIntegrable_velocity a b)
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr
    exact hV.mul_continuousOn hCont.continuousOn isCompact_Icc
  have hLower := (γ.arc lo z.im).integral_simplePole_of_slit hlo z I I_ne_zero
    (fun a ha => γ.rotated_slit_lower z hz ha.2)
  have hUpper := (γ.arc z.im hi).integral_simplePole_of_slit hhi z (-I) (neg_ne_zero.mpr I_ne_zero)
    (fun a ha => γ.rotated_slit_upper z hz ha.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt lo z.im hlo) (hInt z.im hi hhi)]
  exact congrArg₂ (·+·) hLower hUpper

theorem log_rotated_real_difference {d : ℝ} (hd : d ≠ 0) :
    Complex.log (I*(d:ℂ))-Complex.log ((-I)*(d:ℂ)) =
      if 0 < d then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I) := by
  rcases lt_or_gt_of_ne hd with h | h
  · rw [if_neg h.not_gt]
    have hD : I*(d:ℂ) = ((-d:ℝ):ℂ)*(-I) := by push_cast; ring
    have hD' : (-I)*(d:ℂ) = ((-d:ℝ):ℂ)*I := by push_cast; ring
    rw [hD,hD',Complex.log_ofReal_mul (neg_pos.mpr h) (neg_ne_zero.mpr I_ne_zero),
      Complex.log_ofReal_mul (neg_pos.mpr h) I_ne_zero,Complex.log_I,Complex.log_neg_I]
    ring
  · rw [if_pos h,mul_comm I (d:ℂ),mul_comm (-I) (d:ℂ),
      Complex.log_ofReal_mul h I_ne_zero,Complex.log_ofReal_mul h (neg_ne_zero.mpr I_ne_zero),
      Complex.log_I,Complex.log_neg_I]
    ring

theorem VerticalGraph.integral_inv_eq_sign_and_logs (γ : VerticalGraph) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) {lo hi : ℝ} (hlo : lo ≤ z.im) (hhi : z.im ≤ hi) :
    (∫ a in lo..hi, γ.velocity a*(γ.path a-z)⁻¹) =
      (if z.re < (γ.path z.im).re then (Real.pi:ℂ)*I else -((Real.pi:ℂ)*I))+
      (Complex.log ((-I)*(γ.path hi-z))-Complex.log (I*(γ.path lo-z))) := by
  rw [γ.integral_inv_eq_logs z hz hlo hhi]
  have hCross : γ.path z.im-z = (((γ.path z.im).re-z.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,γ.im_path]
  rw [hCross]
  have H := log_rotated_real_difference (sub_ne_zero.mpr hz)
  simp only [sub_pos] at H
  linear_combination H

end

end AggarwalHuang
