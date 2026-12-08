import AggarwalHuang.DysonTwoColorCappedSelfPairSplit

/-! # Genuine native four-pair linearity and symmetry on an open holomorphic domain -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem native_pair_const_mul (c : ℂ) {a b j k : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc j k) (f : ℂ → ℂ) :
    nativeDividedDifferencePair U V (fun z => c*f z)=c*nativeDividedDifferencePair U V f := by
  have hSlope (z w : ℂ) : dslope (fun z => c*f z) z w=c*dslope f z w := by
    by_cases he : z=w
    · subst w
      rw [dslope_same,dslope_same,deriv_const_mul_field]
    · rw [dslope_of_ne _ (Ne.symm he),dslope_of_ne _ (Ne.symm he),slope_def_field,slope_def_field]
      ring
  have hInner (v : ℂ) : U.integral (fun u => dslope (fun z => c*f z) u v)=
      c*U.integral (fun u => dslope f u v) := by
    unfold DysonContourArc.integral
    simp_rw [hSlope,mul_left_comm (U.velocity _) c]
    exact intervalIntegral.integral_const_mul _ _
  unfold nativeDividedDifferencePair
  simp_rw [hInner]
  unfold DysonContourArc.integral
  simp_rw [mul_left_comm (V.velocity _) c]
  exact intervalIntegral.integral_const_mul _ _

theorem nativeReflectedDividedDifferencePair_sub_on_open {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    {S : Set ℂ} (hS : IsOpen S) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f S) (hg : DifferentiableOn ℂ g S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc c d ⊆ S)
    (hUC : U.conjugate.path '' Icc a b ⊆ S) (hVC : V.conjugate.path '' Icc c d ⊆ S) :
    nativeReflectedDividedDifferencePair U V (fun z => f z-g z)=
      nativeReflectedDividedDifferencePair U V f-nativeReflectedDividedDifferencePair U V g := by
  have hPair {l r p q : ℝ} (hlr : l ≤ r) (hpq : p ≤ q)
      (A : DysonContourArc l r) (B : DysonContourArc p q)
      (hA : A.path '' Icc l r ⊆ S) (hB : B.path '' Icc p q ⊆ S) :
      nativeDividedDifferencePair A B (fun z => f z-g z)=
        nativeDividedDifferencePair A B f-nativeDividedDifferencePair A B g := by
    have h := nativeDividedDifferencePair_add_on_open hlr hpq A B hS hf (hg.const_mul (-1)) hA hB
    have hEq : (fun z => f z+(-1:ℂ)*g z)=(fun z => f z-g z) := by funext z;ring
    rw [hEq,native_pair_const_mul] at h
    convert h using 1
    ring
  unfold nativeReflectedDividedDifferencePair
  rw [hPair hab hcd U V hU hV,hPair hab hcd U V.conjugate hU hVC,
    hPair hab hcd U.conjugate V hUC hV,hPair hab hcd U.conjugate V.conjugate hUC hVC]
  ring

theorem nativeReflectedDividedDifferencePair_swap_on_open {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    {S : Set ℂ} (hS : IsOpen S) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc c d ⊆ S)
    (hUC : U.conjugate.path '' Icc a b ⊆ S) (hVC : V.conjugate.path '' Icc c d ⊆ S) :
    nativeReflectedDividedDifferencePair U V f=nativeReflectedDividedDifferencePair V U f := by
  have h00 := nativeDividedDifferencePair_swap_on_open hab hcd U V hS hf hU hV
  have h01 := nativeDividedDifferencePair_swap_on_open hab hcd U V.conjugate hS hf hU hVC
  have h10 := nativeDividedDifferencePair_swap_on_open hab hcd U.conjugate V hS hf hUC hV
  have h11 := nativeDividedDifferencePair_swap_on_open hab hcd U.conjugate V.conjugate hS hf hUC hVC
  unfold nativeReflectedDividedDifferencePair
  linear_combination h00-h01-h10+h11

theorem nativeReflectedDividedDifferencePair_sub_const {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (f : ℂ → ℂ) (C : ℂ) :
    nativeReflectedDividedDifferencePair U V (fun z => f z-C)=nativeReflectedDividedDifferencePair U V f := by
  have hSlope (z w : ℂ) : dslope (fun z => f z-C) z w=dslope f z w := by
    by_cases he : z=w
    · subst w
      rw [dslope_same,dslope_same,deriv_sub_const]
    · rw [dslope_of_ne _ (Ne.symm he),dslope_of_ne _ (Ne.symm he),slope_def_field,slope_def_field]
      ring
  unfold nativeReflectedDividedDifferencePair nativeDividedDifferencePair
  simp_rw [hSlope]

end
end AggarwalHuang
