import AggarwalHuang.DysonSimplePoleDefectGraphSide

/-! # The branch defect also vanishes on the actual descent graph boundary -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
theorem nativeReflectedSimplePoleLogDefect_eq_zero_of_graph_weak_right
    {a b : ℝ} (hab : a ≤ b) (G : VerticalGraph) (U : DysonContourArc a b)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y)) {v : ℂ}
    (hRight : (G.path v.im).re ≤ v.re)
    (hLeft : ∀ r ∈ Icc a b,(U.path r).re < (G.path (U.path r).im).re) :
    nativeReflectedSimplePoleLogDefect U v=0 := by
  have hLeftStar (r : ℝ) (hr : r ∈ Icc a b) :
      (U.conjugate.path r).re < (G.path (U.conjugate.path r).im).re := by
    change (conj (U.path r)).re < (G.path (conj (U.path r)).im).re
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact hLeft r hr
  have hU := U.integral_simplePole_of_slit hab v (-1) (by norm_num) (fun r hr => by
    simpa only [neg_one_mul,neg_sub] using
      sub_mem_slitPlane_of_graph_weak_right_strict_left G hRight (hLeft r hr))
  have hStar := U.conjugate.integral_simplePole_of_slit hab v (-1) (by norm_num) (fun r hr => by
    simpa only [neg_one_mul,neg_sub] using
      sub_mem_slitPlane_of_graph_weak_right_strict_left G hRight (hLeftStar r hr))
  simp only [neg_one_mul,neg_sub] at hU hStar
  unfold nativeReflectedSimplePoleLogDefect
  rw [hU,hStar]
  change ((Complex.log (v-U.path b)-Complex.log (v-U.path a))-
    (Complex.log (v-conj (U.path b))-Complex.log (v-conj (U.path a))))-_ = 0
  ring

end
end AggarwalHuang
