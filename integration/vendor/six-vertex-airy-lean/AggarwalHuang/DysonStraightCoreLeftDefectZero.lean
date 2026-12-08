import AggarwalHuang.DysonStraightCrossCoreGeometry
import AggarwalHuang.DysonArcPoleDefectDerivative

/-! # A true straight cross-core has zero incoming left-arm defect when its only common point is the cutoff -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem native_reflected_left_defect_zero_on_straight_core
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (G : VerticalGraph) (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    (hLeft : ∀ q ∈ Icc a b,(U.path q).re<(G.path (U.path q).im).re)
    {z₀ z₁ : ℂ} (hEnd : U.path b=z₀) (hStart : (U.path a).im=0)
    (hRe : z₀.re<z₁.re) (hRight : (G.path z₁.im).re ≤ z₁.re)
    (hUpper : ∀ q ∈ Icc (0:ℝ) 1,0 < ((straightDysonContourArc z₀ z₁).path q).im)
    (hAvoid : ∀ q ∈ Ioc (0:ℝ) 1,∀ e f : Bool,
      dysonConjugateIf e ((straightDysonContourArc z₀ z₁).path q) ∉
        (if f then U.conjugate else U).path '' Icc a b) :
    ∀ q ∈ Ioc (0:ℝ) 1,∀ e : Bool,
      nativeReflectedSimplePoleLogDefect U
        (dysonConjugateIf e ((straightDysonContourArc z₀ z₁).path q))=0 := by
  intro q hq e
  let K := straightDysonContourArc z₀ z₁
  let P := fun t => dysonConjugateIf e (K.path t)
  have hDP (t : ℝ) : HasDerivAt P (dysonConjugateIf e (z₁-z₀)) t := by
    have h := ((hasDerivAt_id t).ofReal_comp.mul_const (z₁-z₀)).const_add z₀
    cases e
    · simpa only [P,K,straightDysonContourArc,dysonConjugateIf,Bool.false_eq_true,if_false,id_eq,
        Complex.ofReal_one,one_mul] using h
    · simpa only [P,K,straightDysonContourArc,dysonConjugateIf,if_true,id_eq,Function.comp_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,Complex.ofReal_one,one_mul]
        using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h
  have hDE (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (f : Bool) :
      P t-(if f then U.conjugate else U).path b ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hPositive : 0 < t*(z₁.re-z₀.re) := mul_pos ht.1 (sub_pos.mpr hRe)
    cases e <;> cases f <;>
      simpa only [P,K,straightDysonContourArc,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
        DysonContourArc.conjugate,hEnd,Complex.sub_re,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re,add_sub_cancel_left]
        using hPositive
  have hDS (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (f : Bool) :
      P t-(if f then U.conjugate else U).path a ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    have hU := (hUpper t ⟨ht.1.le,ht.2⟩).ne'
    cases e <;> cases f <;>
      simpa only [P,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,DysonContourArc.conjugate,
        Complex.sub_im,Complex.conj_im,hStart,neg_zero,sub_zero,neg_ne_zero] using hU
  have hD (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      HasDerivAt (fun t => nativeReflectedSimplePoleLogDefect U (P t)) 0 t := by
    have h₀ := (hasDerivAt_nativeSimplePoleLogDefect_zero hab U (hAvoid t ht e false)
      (hDE t ht false) (hDS t ht false)).scomp t (hDP t)
    have h₁ := (hasDerivAt_nativeSimplePoleLogDefect_zero hab U.conjugate (hAvoid t ht e true)
      (hDE t ht true) (hDS t ht true)).scomp t (hDP t)
    convert h₀.sub h₁ using 1
    · funext t
      exact nativeReflectedSimplePoleLogDefect_eq_simple_defect_difference U (P t)
    · simp only [smul_zero,sub_self]
  have hConstant : nativeReflectedSimplePoleLogDefect U (P q)=nativeReflectedSimplePoleLogDefect U (P 1) := by
    have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Icc q 1) => (hD t ⟨hq.1.trans_le ht.1,ht.2⟩).hasDerivWithinAt)
      (fun t (_ht : t ∈ Icc q 1) => (show ‖(0:ℂ)‖ ≤ (0:ℝ) by norm_num))
      (convex_Icc q 1) (show q ∈ Icc q 1 from ⟨le_rfl,hq.2⟩) (show (1:ℝ) ∈ Icc q 1 from ⟨hq.2,le_rfl⟩)
    have hEq : nativeReflectedSimplePoleLogDefect U (P 1)-nativeReflectedSimplePoleLogDefect U (P q)=0 :=
      norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hM) (norm_nonneg _))
    exact (sub_eq_zero.mp hEq).symm
  have hRightP : (G.path (P 1).im).re ≤ (P 1).re := by
    cases e
    · simpa only [P,dysonConjugateIf,Bool.false_eq_true,if_false,K,straightDysonContourArc_end] using hRight
    · simpa only [P,dysonConjugateIf,if_true,K,straightDysonContourArc_end,Complex.conj_im,
        hReflect,Complex.conj_re] using hRight
  have hZero := nativeReflectedSimplePoleLogDefect_eq_zero_of_strict_graph_side hab U G hReflect hLeft hRightP
  exact hConstant.trans hZero

end
end AggarwalHuang
