import AggarwalHuang.DysonTiltedEnclosingContour

/-!
# Circular enclosing contours with bounded velocity
-/

namespace AggarwalHuang

open Complex Set
open scoped Interval ComplexConjugate

noncomputable section

def dysonCircularAngle (r q : ℝ) : ℝ := Real.pi*(r-q)/(2*r)

theorem hasDerivAt_dysonCircularAngle (r q : ℝ) :
    HasDerivAt (dysonCircularAngle r) (-(Real.pi/(2*r))) q := by
  have h := ((((hasDerivAt_id q).const_sub r).const_mul Real.pi).div_const (2*r))
  unfold dysonCircularAngle
  simpa only [mul_neg,neg_div,mul_one,id_eq] using h

def dysonCircularUpperArc (r : ℝ) : DysonContourArc (-r) r where
  path := fun q => circleMap 0 r (dysonCircularAngle r q)
  velocity := fun q => ((-(Real.pi/(2*r)):ℝ):ℂ)*
    (circleMap 0 r (dysonCircularAngle r q)*I)
  continuousOn_path := ((continuous_circleMap _ _).comp (by unfold dysonCircularAngle; fun_prop)).continuousOn
  hasDerivWithinAt_path := fun q _ => by
    have h := (hasDerivAt_circleMap (0:ℂ) r (dysonCircularAngle r q)).scomp q
      (hasDerivAt_dysonCircularAngle r q)
    simpa only [Function.comp_def,real_smul,smul_eq_mul] using h.hasDerivWithinAt
  intervalIntegrable_velocity := (show Continuous (fun q : ℝ =>
    ((-(Real.pi/(2*r)):ℝ):ℂ)*(circleMap 0 r (dysonCircularAngle r q)*I)) from
      continuous_const.mul (((continuous_circleMap _ _).comp
        (by unfold dysonCircularAngle; fun_prop)).mul continuous_const)).intervalIntegrable _ _

theorem dysonCircularUpperArc_start {r : ℝ} (hr : 0 < r) :
    (dysonCircularUpperArc r).path (-r) = ((-r:ℝ):ℂ) := by
  have hAngle : dysonCircularAngle r (-r) = Real.pi := by
    unfold dysonCircularAngle
    field_simp [hr.ne']
    ring
  simp [dysonCircularUpperArc,hAngle,circleMap_zero,Complex.exp_mul_I,
    ← Complex.ofReal_sin,← Complex.ofReal_cos]

theorem dysonCircularUpperArc_end {r : ℝ} (hr : 0 < r) :
    (dysonCircularUpperArc r).path r = (r:ℂ) := by
  simp [dysonCircularUpperArc,dysonCircularAngle,circleMap_zero]

theorem dysonCircularUpperArc_im_pos {r q : ℝ} (hr : 0 < r) (hq : q ∈ Ioo (-r) r) :
    0 < ((dysonCircularUpperArc r).path q).im := by
  have hAngle : dysonCircularAngle r q ∈ Ioo 0 Real.pi := by
    constructor
    · exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hq.2)) (by positivity)
    · apply (div_lt_iff₀ (by positivity : 0 < 2*r)).mpr
      have h := mul_lt_mul_of_pos_left hq.1 Real.pi_pos
      nlinarith only [h]
  change 0 < (circleMap 0 r (dysonCircularAngle r q)).im
  rw [im_circleMap_zero]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hAngle.1 hAngle.2)

def dysonCircularEnclosingContour {r : ℝ} (hr : 0 < r) : DysonEnclosingContour (-r) r :=
  let U := dysonCircularUpperArc r
  let D := U.conjugate
  { lower := D
    upper := U
    lower_start := by change conj (U.path (-r)) = _; simp [U,dysonCircularUpperArc_start hr]
    upper_start := dysonCircularUpperArc_start hr
    lower_end := by change conj (U.path r) = _; simp [U,dysonCircularUpperArc_end hr]
    upper_end := dysonCircularUpperArc_end hr
    lower_im_neg := fun q hq => by
      change (conj (U.path q)).im < 0
      rw [Complex.conj_im]
      exact neg_neg_of_pos (dysonCircularUpperArc_im_pos hr hq)
    upper_im_pos := fun q hq => dysonCircularUpperArc_im_pos hr hq
    lower_re_le := fun q _ => by
      change (conj (U.path q)).re ≤ r
      rw [Complex.conj_re]
      exact (Complex.re_le_norm _).trans (by simp [U,dysonCircularUpperArc,abs_of_pos hr])
    upper_re_le := fun q _ =>
      (Complex.re_le_norm _).trans (by simp [U,dysonCircularUpperArc,abs_of_pos hr]) }

theorem norm_dysonCircularUpperArc_velocity {r q : ℝ} (hr : 0 < r) :
    ‖(dysonCircularUpperArc r).velocity q‖ = Real.pi/2 := by
  change ‖((-(Real.pi/(2*r)):ℝ):ℂ)*(circleMap 0 r (dysonCircularAngle r q)*I)‖ = _
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,
    abs_of_pos (div_pos Real.pi_pos (by positivity)),norm_circleMap_zero,
    abs_of_pos hr,Complex.norm_I,mul_one]
  field_simp [hr.ne']

end

end AggarwalHuang
