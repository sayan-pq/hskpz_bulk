import AggarwalHuang.DysonSimplePoleBranchDefect
import AggarwalHuang.CurveDoublePoleLogCrossratio

/-! # Actual support and real part of the finite one-pole branch defect -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem nativeReflectedSimplePoleLogDefect_eq_zero_of_graph_right
    {a b : ℝ} (hab : a ≤ b) (G : VerticalGraph) (U : DysonContourArc a b)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y)) {v : ℂ}
    (hRight : (G.path v.im).re < v.re)
    (hLeft : ∀ r ∈ Icc a b,(U.path r).re < (G.path (U.path r).im).re) :
    nativeReflectedSimplePoleLogDefect U v=0 := by
  have hLeftStar (r : ℝ) (hr : r ∈ Icc a b) :
      (U.conjugate.path r).re < (G.path (U.conjugate.path r).im).re := by
    change (conj (U.path r)).re < (G.path (conj (U.path r)).im).re
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact hLeft r hr
  have hU := U.integral_simplePole_of_slit hab v (-1) (by norm_num) (fun r hr => by
    simpa only [neg_one_mul,neg_sub] using
      sub_mem_slitPlane_of_graph_weak_right_strict_left G hRight.le (hLeft r hr))
  have hStar := U.conjugate.integral_simplePole_of_slit hab v (-1) (by norm_num) (fun r hr => by
    simpa only [neg_one_mul,neg_sub] using
      sub_mem_slitPlane_of_graph_weak_right_strict_left G hRight.le (hLeftStar r hr))
  simp only [neg_one_mul,neg_sub] at hU hStar
  unfold nativeReflectedSimplePoleLogDefect
  rw [hU,hStar]
  change ((Complex.log (v-U.path b)-Complex.log (v-U.path a))-
    (Complex.log (v-conj (U.path b))-Complex.log (v-conj (U.path a))))-_ = 0
  ring

theorem nativeReflectedSimplePoleLogDefect_re_eq_zero
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hVel : ContinuousOn U.velocity (Icc a b))
    (hD : ∀ r ∈ Ioo a b,HasDerivAt U.path (U.velocity r) r) {v : ℂ}
    (hV : v ∉ U.path '' Icc a b) (hVStar : v ∉ U.conjugate.path '' Icc a b) :
    (nativeReflectedSimplePoleLogDefect U v).re=0 := by
  have hNo (r : ℝ) (hr : r ∈ Icc a b) : U.path r ≠ v := fun he => hV ⟨r,hr,he⟩
  have hNoStar (r : ℝ) (hr : r ∈ Icc a b) : U.conjugate.path r ≠ v := fun he => hVStar ⟨r,hr,he⟩
  have hUS := re_integral_curve_simplePole_eq_log_norm hab U.path U.velocity U.continuousOn_path hVel hD v hNo
  have hStarD (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt U.conjugate.path (U.conjugate.velocity r) r :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hD r hr)
  have hStarVel : ContinuousOn U.conjugate.velocity (Icc a b) :=
    Complex.continuous_conj.comp_continuousOn hVel
  have hStar := re_integral_curve_simplePole_eq_log_norm hab U.conjugate.path U.conjugate.velocity
    U.conjugate.continuousOn_path hStarVel hStarD v hNoStar
  have hInt (V : DysonContourArc a b) : V.integral (fun z => (z-v)⁻¹)=
      ∫ r in a..b,V.velocity r/(V.path r-v) := by
    simp only [DysonContourArc.integral,div_eq_mul_inv]
  unfold nativeReflectedSimplePoleLogDefect
  rw [hInt U,hInt U.conjugate]
  simp only [Complex.sub_re,Complex.log_re,hUS,hStar]
  change (Real.log ‖U.path b-v‖-Real.log ‖U.path a-v‖-
    (Real.log ‖conj (U.path b)-v‖-Real.log ‖conj (U.path a)-v‖))-
    ((Real.log ‖v-U.path b‖-Real.log ‖v-conj (U.path b)‖)-
    (Real.log ‖v-U.path a‖-Real.log ‖v-conj (U.path a)‖))=0
  simp only [norm_sub_rev]
  ring

end
end AggarwalHuang
