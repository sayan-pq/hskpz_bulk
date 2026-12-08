import AggarwalHuang.DysonArcBranchDefectReciprocity
import AggarwalHuang.DysonReflectedBranchCorrectionPair
import AggarwalHuang.VerticalGraphPole

/-! # A true graph side gives an exact principal-log primitive

A left-of-graph arc cannot meet the principal-log cut viewed from a point on
or to the right of that graph.  The reflected statement uses the actual graph
reflection, so it contains no winding-number assumption.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem nativeSimplePoleLogDefect_eq_zero_of_graph_right
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) (G : VerticalGraph)
    (hLeft : ∀ q ∈ Icc a b,(U.path q).re < (G.path (U.path q).im).re)
    {v : ℂ} (hRight : (G.path v.im).re ≤ v.re) :
    nativeSimplePoleLogDefect U v=0 := by
  have hSlit (q : ℝ) (hq : q ∈ Icc a b) : v-U.path q ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    by_cases hI : (v-U.path q).im=0
    · left
      have hHeight : (U.path q).im=v.im := by
        rw [Complex.sub_im] at hI
        linarith only [hI]
      have h := hLeft q hq
      rw [hHeight] at h
      simpa only [Complex.sub_re] using sub_pos.mpr (h.trans_le hRight)
    · exact Or.inr hI
  have hInt : U.integral (fun u => (u-v)⁻¹)=Complex.log (v-U.path b)-Complex.log (v-U.path a) := by
    apply U.integral_eq_sub_of_primitive hab (F:=fun u => Complex.log (v-u))
    · rintro u ⟨q,hq,rfl⟩
      have h := (Complex.hasDerivAt_log (hSlit q hq)).comp (U.path q)
        ((hasDerivAt_const (U.path q) v).sub (hasDerivAt_id (U.path q)))
      simp only [Function.comp_def, Pi.sub_def, id_eq, zero_sub, mul_neg_one] at h
      convert h using 1
      rw [show U.path q-v=-(v-U.path q) by ring,inv_neg]
    · apply (continuousOn_id.sub continuousOn_const).inv₀
      rintro _ ⟨q,hq,rfl⟩ he
      change U.path q-v=0 at he
      exact Complex.slitPlane_ne_zero (hSlit q hq) (by rw [sub_eq_zero.mp he,sub_self])
  unfold nativeSimplePoleLogDefect
  rw [hInt,sub_self]

theorem nativeReflectedSimplePoleLogDefect_eq_zero_of_strict_graph_side
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) (G : VerticalGraph)
    (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    (hLeft : ∀ q ∈ Icc a b,(U.path q).re < (G.path (U.path q).im).re)
    {v : ℂ} (hRight : (G.path v.im).re ≤ v.re) :
    nativeReflectedSimplePoleLogDefect U v=0 := by
  have hLeftStar (q : ℝ) (hq : q ∈ Icc a b) :
      (U.conjugate.path q).re < (G.path (U.conjugate.path q).im).re := by
    change (conj (U.path q)).re < (G.path (conj (U.path q)).im).re
    simpa only [Complex.conj_re,Complex.conj_im,hReflect] using hLeft q hq
  rw [nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference]
  rw [nativeSimplePoleLogDefect_eq_zero_of_graph_right hab U G hLeft hRight,
    nativeSimplePoleLogDefect_eq_zero_of_graph_right hab U.conjugate G hLeftStar hRight,sub_self]

end
end AggarwalHuang
