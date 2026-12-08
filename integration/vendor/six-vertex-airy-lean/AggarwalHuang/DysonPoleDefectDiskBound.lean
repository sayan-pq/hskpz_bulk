import AggarwalHuang.DysonSimplePoleDefectGraphBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A genuine small-disk bound for the finite reflected pole defect

The whole arc and its reflection must avoid the disk. The estimate follows
from a small-ratio logarithmic primitive and does not bound the winding
of an arbitrary arc around an arbitrary point.
-/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_principalLog_sub_le_of_relative_half {a b : ℂ} (hb : b ≠ 0)
    (hClose : ‖a-b‖ ≤ ‖b‖/2) :
    ‖Complex.log a-Complex.log b‖ ≤ 1+2*Real.pi := by
  have hbN : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hUpper : ‖a‖ ≤ 3/2*‖b‖ := by
    have h := norm_add_le (a-b) b
    rw [sub_add_cancel] at h
    linarith only [h,hClose]
  have hLower : ‖b‖/2 ≤ ‖a‖ := by
    have h := norm_add_le (b-a) a
    rw [sub_add_cancel,norm_sub_rev] at h
    linarith only [h,hClose]
  have haN : 0 < ‖a‖ := by linarith only [hLower,hbN]
  have hRatio : 0 < ‖a‖/‖b‖ := div_pos haN hbN
  have hRatioUpper : ‖a‖/‖b‖ ≤ 3/2 := (div_le_iff₀ hbN).mpr hUpper
  have hRatioLower : 1/2 ≤ ‖a‖/‖b‖ := (le_div_iff₀ hbN).mpr (by linarith only [hLower])
  have hInv : (‖a‖/‖b‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hRatio).mpr (by linarith only [hRatioLower])
  have hLog : |Real.log (‖a‖/‖b‖)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith only [Real.one_sub_inv_le_log_of_pos hRatio,hInv],
      by linarith only [Real.log_le_sub_one_of_pos hRatio,hRatioUpper]⟩
  have hRe : |(Complex.log a-Complex.log b).re| ≤ 1 := by
    simpa only [Complex.sub_re,Complex.log_re,Real.log_div haN.ne' hbN.ne'] using hLog
  have hIm : |(Complex.log a-Complex.log b).im| ≤ 2*Real.pi := by
    have h := abs_add_le (Complex.arg a) (-(Complex.arg b))
    simp only [←sub_eq_add_neg,abs_neg] at h
    simp only [Complex.sub_im,Complex.log_im]
    linarith only [h,Complex.abs_arg_le_pi a,Complex.abs_arg_le_pi b]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hRe hIm)

private theorem hasDerivAt_log_pole_ratio {s v z : ℂ} (hzs : z-s ≠ 0)
    (hSmall : ‖(v-s)/(z-s)‖ ≤ 1/2) :
    HasDerivAt (fun w : ℂ => Complex.log (1-(v-s)/(w-s)))
      ((z-v)⁻¹-(z-s)⁻¹) z := by
  have hSlit : 1-(v-s)/(z-s) ∈ Complex.slitPlane := by
    simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
      (show ‖-((v-s)/(z-s))‖ < 1 from by rw [norm_neg];linarith only [hSmall])
  have hNZ := Complex.slitPlane_ne_zero hSlit
  have hZV : z-v ≠ 0 := by
    intro he
    have hRat : (v-s)/(z-s)=1 := by rw [←sub_eq_zero.mp he,div_self hzs]
    rw [hRat,norm_one] at hSmall
    linarith only [hSmall]
  have hInner := (hasDerivAt_const z (1:ℂ)).sub
    ((hasDerivAt_const z (v-s)).div ((hasDerivAt_id z).sub_const s) hzs)
  convert (Complex.hasDerivAt_log hSlit).comp z hInner using 1
  dsimp only [id_eq]
  field_simp [hzs,hZV,hNZ]
  ring

theorem DysonContourArc.norm_integral_simplePole_sub_le_of_outside_disk
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) (U : DysonContourArc a b) {s v : ℂ}
    (hSmall : ‖v-s‖ ≤ R/2) (hOutside : ∀ q ∈ Icc a b,R ≤ ‖U.path q-s‖) :
    ‖U.integral (fun z => (z-v)⁻¹)-U.integral (fun z => (z-s)⁻¹)‖ ≤ 3/2 := by
  let P := fun z : ℂ => Complex.log (1-(v-s)/(z-s))
  have hN (z : ℂ) (hz : z ∈ U.path '' Icc a b) : 0 < ‖z-s‖ := by
    obtain ⟨q,hq,rfl⟩ := hz
    exact hR.trans_le (hOutside q hq)
  have hRatio (z : ℂ) (hz : z ∈ U.path '' Icc a b) : ‖(v-s)/(z-s)‖ ≤ 1/2 := by
    rw [norm_div]
    apply (div_le_iff₀ (hN z hz)).mpr
    obtain ⟨q,hq,rfl⟩ := hz
    linarith only [hOutside q hq,hSmall]
  have hZS (z : ℂ) (hz : z ∈ U.path '' Icc a b) : z-s ≠ 0 := norm_ne_zero_iff.mp (hN z hz).ne'
  have hZV (z : ℂ) (hz : z ∈ U.path '' Icc a b) : z-v ≠ 0 := by
    intro he
    have h := hRatio z hz
    rw [←sub_eq_zero.mp he,div_self (hZS z hz),norm_one] at h
    linarith only [h]
  have hC₁ : ContinuousOn (fun z : ℂ => (z-v)⁻¹) (U.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hZV
  have hC₂ : ContinuousOn (fun z : ℂ => (z-s)⁻¹) (U.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hZS
  have hI : U.integral (fun z => (z-v)⁻¹)-U.integral (fun z => (z-s)⁻¹)=P (U.path b)-P (U.path a) := by
    have hEq : U.integral (fun z => (z-v)⁻¹)-U.integral (fun z => (z-s)⁻¹)=
        U.integral (fun z => (z-v)⁻¹-(z-s)⁻¹) := by
      unfold DysonContourArc.integral
      rw [←intervalIntegral.integral_sub (U.intervalIntegrable_integrand hab hC₁) (U.intervalIntegrable_integrand hab hC₂)]
      apply intervalIntegral.integral_congr
      intro q _
      dsimp only
      ring
    rw [hEq]
    exact U.integral_eq_sub_of_primitive hab
      (fun z hz => hasDerivAt_log_pole_ratio (hZS z hz) (hRatio z hz)) (hC₁.sub hC₂)
  have hP (q : ℝ) (hq : q ∈ Icc a b) : ‖P (U.path q)‖ ≤ 3/4 := by
    have h := Complex.norm_log_one_add_half_le_self
      (z:= -((v-s)/(U.path q-s))) (by rw [norm_neg];exact hRatio _ (mem_image_of_mem _ hq))
    simp only [norm_neg,←sub_eq_add_neg] at h
    exact h.trans (by have h' := hRatio _ (mem_image_of_mem _ hq);linarith only [h'])
  rw [hI]
  exact (norm_sub_le _ _).trans (by linarith only [hP b (right_mem_Icc.mpr hab),hP a (left_mem_Icc.mpr hab)])

theorem norm_nativeReflectedSimplePoleLogDefect_le_forty_of_outside_disk
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) (U : DysonContourArc a b) {s v : ℂ}
    (hSmall : ‖v-s‖ ≤ R/2)
    (hOutside : ∀ q ∈ Icc a b,R ≤ ‖U.path q-s‖)
    (hOutsideStar : ∀ q ∈ Icc a b,R ≤ ‖U.conjugate.path q-s‖)
    (hZero : nativeReflectedSimplePoleLogDefect U s=0) :
    ‖nativeReflectedSimplePoleLogDefect U v‖ ≤ 40 := by
  have hIU := U.norm_integral_simplePole_sub_le_of_outside_disk hab hR hSmall hOutside
  have hIS := U.conjugate.norm_integral_simplePole_sub_le_of_outside_disk hab hR hSmall hOutsideStar
  have hLog (z : ℂ) (hz : R ≤ ‖z-s‖) :
      ‖Complex.log (v-z)-Complex.log (s-z)‖ ≤ 1+2*Real.pi := by
    have hN : 0 < ‖s-z‖ := by rw [norm_sub_rev];exact hR.trans_le hz
    apply norm_principalLog_sub_le_of_relative_half (norm_ne_zero_iff.mp hN.ne')
    have hEq : (v-z)-(s-z)=v-s := by ring
    rw [hEq,norm_sub_rev s z]
    linarith only [hSmall,hz]
  let A := Complex.log (v-U.path b)-Complex.log (s-U.path b)
  let B := Complex.log (v-U.conjugate.path b)-Complex.log (s-U.conjugate.path b)
  let C := Complex.log (v-U.path a)-Complex.log (s-U.path a)
  let D := Complex.log (v-U.conjugate.path a)-Complex.log (s-U.conjugate.path a)
  have hABCD : ‖(A-B)-(C-D)‖ ≤ 4+8*Real.pi := by
    have hAB := (norm_sub_le A B).trans (add_le_add
      (hLog _ (hOutside b (right_mem_Icc.mpr hab))) (hLog _ (hOutsideStar b (right_mem_Icc.mpr hab))))
    have hCD := (norm_sub_le C D).trans (add_le_add
      (hLog _ (hOutside a (left_mem_Icc.mpr hab))) (hLog _ (hOutsideStar a (left_mem_Icc.mpr hab))))
    exact (norm_sub_le (A-B) (C-D)).trans (by linarith only [hAB,hCD])
  have hEq : nativeReflectedSimplePoleLogDefect U v-nativeReflectedSimplePoleLogDefect U s=
      (U.integral (fun z => (z-v)⁻¹)-U.integral (fun z => (z-s)⁻¹))-
        (U.conjugate.integral (fun z => (z-v)⁻¹)-U.conjugate.integral (fun z => (z-s)⁻¹))-
        ((A-B)-(C-D)) := by
    dsimp only [nativeReflectedSimplePoleLogDefect,A,B,C,D,DysonContourArc.conjugate]
    ring
  rw [hZero,sub_zero] at hEq
  rw [hEq]
  have h₁ := norm_sub_le (U.integral (fun z => (z-v)⁻¹)-U.integral (fun z => (z-s)⁻¹))
    (U.conjugate.integral (fun z => (z-v)⁻¹)-U.conjugate.integral (fun z => (z-s)⁻¹))
  have h₂ := norm_sub_le
    ((U.integral (fun z => (z-v)⁻¹)-U.integral (fun z => (z-s)⁻¹))-
      (U.conjugate.integral (fun z => (z-v)⁻¹)-U.conjugate.integral (fun z => (z-s)⁻¹))) ((A-B)-(C-D))
  linarith only [h₁,h₂,hIU,hIS,hABCD,Real.pi_lt_four]

end
end AggarwalHuang
