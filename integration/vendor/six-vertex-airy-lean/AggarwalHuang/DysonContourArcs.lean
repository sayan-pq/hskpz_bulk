import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Complex integrals along upper and lower arcs

A specified right derivative permits finitely many corners. The
integrable velocity permits endpoint parameterizations with unbounded
derivative. The orientation is from left to right along the lower
arc and from right to left along the upper arc.
-/

namespace AggarwalHuang

open Complex Filter Function MeasureTheory Metric Set
open scoped Topology

noncomputable section

structure DysonContourArc (a b : ℝ) where
  path : ℝ → ℂ
  velocity : ℝ → ℂ
  continuousOn_path : ContinuousOn path (Icc a b)
  hasDerivWithinAt_path : ∀ u ∈ Ioo a b, HasDerivWithinAt path (velocity u) (Ioi u) u
  intervalIntegrable_velocity : IntervalIntegrable velocity volume a b

def DysonContourArc.integral {a b : ℝ} (γ : DysonContourArc a b) (f : ℂ → ℂ) : ℂ :=
  ∫ u in a..b, γ.velocity u*f (γ.path u)

theorem DysonContourArc.intervalIntegrable_integrand {a b : ℝ} (hab : a ≤ b)
    (γ : DysonContourArc a b) {f : ℂ → ℂ} (hf : ContinuousOn f (γ.path '' Icc a b)) :
    IntervalIntegrable (fun u => γ.velocity u*f (γ.path u)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top]
  have hV := (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp
    γ.intervalIntegrable_velocity
  exact hV.mul_continuousOn (hf.comp γ.continuousOn_path (mapsTo_image _ _)) isCompact_Icc

theorem DysonContourArc.integral_eq_sub_of_primitive {a b : ℝ} (hab : a ≤ b)
    (γ : DysonContourArc a b) {f F : ℂ → ℂ}
    (hF : ∀ z ∈ γ.path '' Icc a b, HasDerivAt F (f z) z)
    (hf : ContinuousOn f (γ.path '' Icc a b)) :
    γ.integral f = F (γ.path b)-F (γ.path a) := by
  have hFCont : ContinuousOn F (γ.path '' Icc a b) :=
    fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hCont : ContinuousOn (F ∘ γ.path) (Icc a b) :=
    hFCont.comp γ.continuousOn_path (mapsTo_image _ _)
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hCont
    (fun u hu => (hF _ (mem_image_of_mem _ ⟨hu.1.le,hu.2.le⟩)).scomp_hasDerivWithinAt u
      (γ.hasDerivWithinAt_path u hu))
    (γ.intervalIntegrable_integrand hab hf)

def dysonTwoArcIntegral {a b : ℝ} (lower upper : DysonContourArc a b)
    (f : ℂ → ℂ) : ℂ := lower.integral f-upper.integral f

theorem dysonTwoArcIntegral_eq_zero_of_differentiable {a b : ℝ} (hab : a ≤ b)
    (lower upper : DysonContourArc a b)
    (hL : lower.path a = upper.path a) (hR : lower.path b = upper.path b)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) : dysonTwoArcIntegral lower upper f = 0 := by
  let K := lower.path '' Icc a b ∪ upper.path '' Icc a b
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn lower.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn upper.continuousOn_path)
  obtain ⟨R,hB⟩ := hK.isBounded.subset_ball (0:ℂ)
  obtain ⟨F,hF⟩ := (hf.differentiableOn : DifferentiableOn ℂ f (ball 0 R)).isExactOn_ball
  unfold dysonTwoArcIntegral
  rw [lower.integral_eq_sub_of_primitive hab (fun z hz => hF z (hB (Or.inl hz)))
    hf.continuous.continuousOn,
    upper.integral_eq_sub_of_primitive hab (fun z hz => hF z (hB (Or.inr hz)))
      hf.continuous.continuousOn,hL,hR,sub_self]

theorem hasDerivAt_log_rotated {r q z : ℂ} (hr : r ≠ 0)
    (hz : r*(z-q) ∈ Complex.slitPlane) :
    HasDerivAt (fun w => Complex.log (r*(w-q))) (z-q)⁻¹ z := by
  have h := (Complex.hasDerivAt_log hz).comp z (((hasDerivAt_id z).sub_const q).const_mul r)
  convert h using 1
  · rfl
  · rw [mul_one,mul_inv,mul_comm r⁻¹ (z-q)⁻¹,inv_mul_cancel_right₀ hr]

theorem DysonContourArc.integral_simplePole_of_slit {a b : ℝ} (hab : a ≤ b)
    (γ : DysonContourArc a b) (q r : ℂ) (hr : r ≠ 0)
    (hSlit : ∀ u ∈ Icc a b, r*(γ.path u-q) ∈ Complex.slitPlane) :
    γ.integral (fun z => (z-q)⁻¹) =
      Complex.log (r*(γ.path b-q))-Complex.log (r*(γ.path a-q)) := by
  apply γ.integral_eq_sub_of_primitive hab (F := fun w => Complex.log (r*(w-q)))
  · rintro _ ⟨u,hu,rfl⟩
    exact hasDerivAt_log_rotated hr (hSlit u hu)
  · apply (continuousOn_id.sub continuousOn_const).inv₀
    rintro _ ⟨u,hu,rfl⟩ hZero
    change γ.path u-q = 0 at hZero
    exact Complex.slitPlane_ne_zero (hSlit u hu) (by rw [hZero,mul_zero])

structure DysonEnclosingContour (a b : ℝ) where
  lower : DysonContourArc a b
  upper : DysonContourArc a b
  lower_start : lower.path a = (a:ℂ)
  upper_start : upper.path a = (a:ℂ)
  lower_end : lower.path b = (b:ℂ)
  upper_end : upper.path b = (b:ℂ)
  lower_im_neg : ∀ u ∈ Ioo a b, (lower.path u).im < 0
  upper_im_pos : ∀ u ∈ Ioo a b, 0 < (upper.path u).im
  lower_re_le : ∀ u ∈ Icc a b, (lower.path u).re ≤ b
  upper_re_le : ∀ u ∈ Icc a b, (upper.path u).re ≤ b

def DysonEnclosingContour.integral {a b : ℝ} (Γ : DysonEnclosingContour a b)
    (f : ℂ → ℂ) : ℂ := dysonTwoArcIntegral Γ.lower Γ.upper f

private theorem imaginary_rotation_real_mem_slitPlane (r : ℂ) {d : ℝ}
    (hr : r.im ≠ 0) (hd : d ≠ 0) : r*(d:ℂ) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  simpa only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add] using
    mul_ne_zero hr hd

theorem DysonEnclosingContour.integral_simplePole_inside {a b q : ℝ}
    (Γ : DysonEnclosingContour a b) (hq : q ∈ Ioo a b) :
    Γ.integral (fun z => (z-(q:ℂ))⁻¹) = (2*Real.pi*I:ℂ) := by
  have hab : a ≤ b := hq.1.le.trans hq.2.le
  have hLower (u : ℝ) (hu : u ∈ Icc a b) :
      I*(Γ.lower.path u-(q:ℂ)) ∈ Complex.slitPlane := by
    rcases hu.1.eq_or_lt with rfl | hL
    · rw [Γ.lower_start,← Complex.ofReal_sub]
      exact imaginary_rotation_real_mem_slitPlane I (by simp) (sub_ne_zero.mpr hq.1.ne)
    rcases hu.2.eq_or_lt with rfl | hR
    · rw [Γ.lower_end,← Complex.ofReal_sub]
      exact imaginary_rotation_real_mem_slitPlane I (by simp) (sub_ne_zero.mpr hq.2.ne')
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [Complex.mul_re,Complex.sub_im] using neg_pos.mpr (Γ.lower_im_neg u ⟨hL,hR⟩)
  have hUpper (u : ℝ) (hu : u ∈ Icc a b) :
      (-I)*(Γ.upper.path u-(q:ℂ)) ∈ Complex.slitPlane := by
    rcases hu.1.eq_or_lt with rfl | hL
    · rw [Γ.upper_start,← Complex.ofReal_sub]
      exact imaginary_rotation_real_mem_slitPlane (-I) (by simp) (sub_ne_zero.mpr hq.1.ne)
    rcases hu.2.eq_or_lt with rfl | hR
    · rw [Γ.upper_end,← Complex.ofReal_sub]
      exact imaginary_rotation_real_mem_slitPlane (-I) (by simp) (sub_ne_zero.mpr hq.2.ne')
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [Complex.mul_re,Complex.sub_im] using Γ.upper_im_pos u ⟨hL,hR⟩
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral
  rw [Γ.lower.integral_simplePole_of_slit hab q I I_ne_zero hLower,
    Γ.upper.integral_simplePole_of_slit hab q (-I) (neg_ne_zero.mpr I_ne_zero) hUpper,
    Γ.lower_start,Γ.lower_end,Γ.upper_start,Γ.upper_end]
  have hBr (r : ℂ) : r*((b:ℂ)-(q:ℂ)) = ((b-q:ℝ):ℂ)*r := by push_cast; ring
  have hAr (r : ℂ) : r*((a:ℂ)-(q:ℂ)) = ((q-a:ℝ):ℂ)*(-r) := by push_cast; ring
  rw [hBr I,hBr (-I),hAr I,hAr (-I),neg_neg,
    Complex.log_ofReal_mul (sub_pos.mpr hq.2) I_ne_zero,
    Complex.log_ofReal_mul (sub_pos.mpr hq.2) (neg_ne_zero.mpr I_ne_zero),
    Complex.log_ofReal_mul (sub_pos.mpr hq.1) I_ne_zero,
    Complex.log_ofReal_mul (sub_pos.mpr hq.1) (neg_ne_zero.mpr I_ne_zero),
    Complex.log_I,Complex.log_neg_I]
  ring

theorem DysonEnclosingContour.integral_simplePole_right {a b : ℝ}
    (hab : a ≤ b) (Γ : DysonEnclosingContour a b) {w : ℂ} (hw : b < w.re) :
    Γ.integral (fun z => (z-w)⁻¹) = 0 := by
  have hLower (u : ℝ) (hu : u ∈ Icc a b) :
      (-1:ℂ)*(Γ.lower.path u-w) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [Complex.sub_re] using sub_pos.mpr ((Γ.lower_re_le u hu).trans_lt hw)
  have hUpper (u : ℝ) (hu : u ∈ Icc a b) :
      (-1:ℂ)*(Γ.upper.path u-w) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [Complex.sub_re] using sub_pos.mpr ((Γ.upper_re_le u hu).trans_lt hw)
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral
  rw [Γ.lower.integral_simplePole_of_slit hab w (-1) (by norm_num) hLower,
    Γ.upper.integral_simplePole_of_slit hab w (-1) (by norm_num) hUpper,
    Γ.lower_start,Γ.lower_end,Γ.upper_start,Γ.upper_end,sub_self]

theorem DysonEnclosingContour.integral_congr {a b : ℝ} (hab : a ≤ b)
    (Γ : DysonEnclosingContour a b) {f g : ℂ → ℂ}
    (hL : EqOn f g (Γ.lower.path '' Icc a b))
    (hU : EqOn f g (Γ.upper.path '' Icc a b)) : Γ.integral f = Γ.integral g := by
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral DysonContourArc.integral
  congr 1
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact congrArg (fun v => Γ.lower.velocity u*v) (hL (mem_image_of_mem _ hu))
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact congrArg (fun v => Γ.upper.velocity u*v) (hU (mem_image_of_mem _ hu))

theorem DysonEnclosingContour.integral_add {a b : ℝ} (hab : a ≤ b)
    (Γ : DysonEnclosingContour a b) {f g : ℂ → ℂ}
    (hfL : ContinuousOn f (Γ.lower.path '' Icc a b)) (hgL : ContinuousOn g (Γ.lower.path '' Icc a b))
    (hfU : ContinuousOn f (Γ.upper.path '' Icc a b)) (hgU : ContinuousOn g (Γ.upper.path '' Icc a b)) :
    Γ.integral (fun z => f z+g z) = Γ.integral f+Γ.integral g := by
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral DysonContourArc.integral
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (Γ.lower.intervalIntegrable_integrand hab hfL)
    (Γ.lower.intervalIntegrable_integrand hab hgL),
    intervalIntegral.integral_add (Γ.upper.intervalIntegrable_integrand hab hfU)
      (Γ.upper.intervalIntegrable_integrand hab hgU)]
  ring

theorem DysonEnclosingContour.integral_const_mul {a b : ℝ} (Γ : DysonEnclosingContour a b)
    (c : ℂ) (f : ℂ → ℂ) : Γ.integral (fun z => c*f z) = c*Γ.integral f := by
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral DysonContourArc.integral
  simp_rw [mul_left_comm _ c,intervalIntegral.integral_const_mul,mul_sub]

theorem DysonEnclosingContour.integral_finset_sum {ι : Type*} {a b : ℝ} (hab : a ≤ b)
    (Γ : DysonEnclosingContour a b) (s : Finset ι) (f : ι → ℂ → ℂ)
    (hfL : ∀ i ∈ s, ContinuousOn (f i) (Γ.lower.path '' Icc a b))
    (hfU : ∀ i ∈ s, ContinuousOn (f i) (Γ.upper.path '' Icc a b)) :
    Γ.integral (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, Γ.integral (f i) := by
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral DysonContourArc.integral
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i hi => Γ.lower.intervalIntegrable_integrand hab (hfL i hi)),
    intervalIntegral.integral_finsetSum (fun i hi => Γ.upper.intervalIntegrable_integrand hab (hfU i hi)),
    Finset.sum_sub_distrib]

theorem DysonEnclosingContour.integral_numerator_pole {a b : ℝ} (hab : a ≤ b)
    (Γ : DysonEnclosingContour a b) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (q : ℂ)
    (hL : q ∉ Γ.lower.path '' Icc a b) (hU : q ∉ Γ.upper.path '' Icc a b) :
    Γ.integral (fun z => f z/(z-q)) = f q*Γ.integral (fun z => (z-q)⁻¹) := by
  let g := dslope f q
  have hg : Differentiable ℂ g := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := univ) (by simp)).mpr hf.differentiableOn)
  have hEq {γ : DysonContourArc a b} (h : q ∉ γ.path '' Icc a b) :
      EqOn (fun z => f z/(z-q)) (fun z => g z+f q*(z-q)⁻¹) (γ.path '' Icc a b) := by
    intro z hz
    have hne : z ≠ q := fun he => h (he ▸ hz)
    change f z/(z-q) = dslope f q z+f q*(z-q)⁻¹
    rw [dslope_of_ne f hne,slope_def_field]
    ring
  have hP {γ : DysonContourArc a b} (h : q ∉ γ.path '' Icc a b) :
      ContinuousOn (fun z => f q*(z-q)⁻¹) (γ.path '' Icc a b) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero.mpr fun he => h (he ▸ hz)))
  rw [Γ.integral_congr hab (hEq hL) (hEq hU),
    Γ.integral_add hab hg.continuous.continuousOn (hP hL) hg.continuous.continuousOn (hP hU),
    Γ.integral_const_mul,
    show Γ.integral g = 0 from dysonTwoArcIntegral_eq_zero_of_differentiable hab Γ.lower Γ.upper
      (Γ.lower_start.trans Γ.upper_start.symm) (Γ.lower_end.trans Γ.upper_end.symm) hg,
    zero_add]

end

end AggarwalHuang
