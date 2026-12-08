import AggarwalHuang.DysonJoinedArc
import AggarwalHuang.DysonCircularPhaseResidue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# An enclosing contour with a tilted straight segment near a complex saddle
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

def DysonContourArc.conjugate {a b : ℝ} (γ : DysonContourArc a b) : DysonContourArc a b where
  path := fun u => conj (γ.path u)
  velocity := fun u => conj (γ.velocity u)
  continuousOn_path := Complex.continuous_conj.comp_continuousOn γ.continuousOn_path
  hasDerivWithinAt_path := fun u hu => by
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt u (γ.hasDerivWithinAt_path u hu)
  intervalIntegrable_velocity := by
    constructor
    · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp γ.intervalIntegrable_velocity.1
    · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp γ.intervalIntegrable_velocity.2

/-- A circular left part and a straight right part give an explicit
upper arc. The lower arc is its complex conjugate. -/
theorem exists_dysonTiltedEnclosingContour {r b s α : ℝ} (hr : 0<r)
    (hs : -r<s) (hsb : s<b) (hrb : r≤b) (hα : α∈Ioo 0 Real.pi)
    (hJoin : circleMap (0:ℂ) r α=(s:ℂ)+((2*(b-s):ℝ):ℂ)*I) :
    ∃ Γ : DysonEnclosingContour (-r) b,
      let θ (q : ℝ) := Real.pi-(Real.pi-α)*(q+r)/(s+r)
      Γ.upper.path = joinedContourPath s (fun q => circleMap (0:ℂ) r (θ q))
        (fun q => (q:ℂ)+((2*(b-q):ℝ):ℂ)*I) ∧
      Γ.lower.path = (fun q => conj (Γ.upper.path q)) := by
  let θ (q : ℝ) := Real.pi-(Real.pi-α)*(q+r)/(s+r)
  let θ' := -(Real.pi-α)/(s+r)
  let L (q : ℝ) := circleMap (0:ℂ) r (θ q)
  let L' (q : ℝ) := (θ':ℂ)*(circleMap (0:ℂ) r (θ q)*I)
  let R (q : ℝ) := (q:ℂ)+((2*(b-q):ℝ):ℂ)*I
  let R' (_q : ℝ) := (1:ℂ)-2*I
  have hSR : 0<s+r := by linarith only [hs]
  have hΘ (q : ℝ) : HasDerivAt θ θ' q := by
    have h := (((((hasDerivAt_id q).add_const r).const_mul (Real.pi-α)).div_const (s+r)).const_sub Real.pi)
    simpa only [θ,θ',id_eq,mul_one,neg_div] using h
  have hL (q : ℝ) : HasDerivAt L (L' q) q := by
    simpa only [Function.comp_def, smul_eq_mul, real_smul, L, L'] using
      (hasDerivAt_circleMap (0:ℂ) r (θ q)).scomp q (hΘ q)
  have hR (q : ℝ) : HasDerivAt R (R' q) q := by
    have h := (hasDerivAt_id q).ofReal_comp.add
      (((((hasDerivAt_id q).const_sub b).const_mul 2).ofReal_comp).mul_const I)
    convert h using 1
    · rfl
    · simp [R', sub_eq_add_neg]
  have hΘs : θ s=α := by
    unfold θ
    field_simp [hSR.ne']
    ring
  have hContL : Continuous L := (continuous_circleMap _ _).comp (by unfold θ; fun_prop)
  have hContR : Continuous R := by unfold R; fun_prop
  have hContL' : Continuous L' := by
    unfold L'
    exact continuous_const.mul ((continuous_circleMap _ _ |>.comp (by unfold θ; fun_prop)).mul continuous_const)
  have hContR' : Continuous R' := continuous_const
  have hJ : L s=R s := by rw [show L s=circleMap 0 r (θ s) from rfl,hΘs]; exact hJoin
  let U := joinedDysonContourArc (-r) b s hContL hContR hContL' hContR' hL hR hJ
  let D := U.conjugate
  have hStart : U.path (-r)=(-r:ℝ) := by
    change joinedContourPath s L R (-r)=_
    rw [joinedContourPath,if_pos hs.le]
    simp [L,θ,circleMap_zero,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  have hEnd : U.path b=(b:ℂ) := by
    change joinedContourPath s L R b=_
    simp [joinedContourPath,hsb.not_ge,R]
  have hPos (q : ℝ) (hq : q∈Ioo (-r) b) : 0<(U.path q).im := by
    change 0<(joinedContourPath s L R q).im
    unfold joinedContourPath
    split_ifs with hq'
    · have hΘl : 0<θ q := by
        have hFrac : (q+r)/(s+r)≤1 := (div_le_one hSR).2 (by linarith only [hq'])
        have hMul := mul_le_mul_of_nonneg_left hFrac (show 0≤Real.pi-α by linarith [hα.2])
        rw [← mul_div_assoc] at hMul
        unfold θ
        nlinarith only [hMul,hα.1]
      have hΘu : θ q<Real.pi := by
        unfold θ
        have hQ : 0<q+r := by linarith only [hq.1]
        have hP := div_pos (mul_pos (sub_pos.mpr hα.2) hQ) hSR
        linarith only [hP]
      change 0<(circleMap 0 r (θ q)).im
      rw [im_circleMap_zero]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hΘl hΘu)
    · simp only [R,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add]
      linarith only [hq.2]
  have hReal (q : ℝ) (hq : q∈Icc (-r) b) : (U.path q).re≤b := by
    change (joinedContourPath s L R q).re≤b
    unfold joinedContourPath
    split_ifs
    · exact (Complex.re_le_norm _).trans (by simpa [L,abs_of_pos hr] using hrb)
    · simpa only [R,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] using hq.2
  refine ⟨⟨D,U,?_,hStart,?_,hEnd,?_,hPos,?_,hReal⟩,rfl,rfl⟩
  · change conj (U.path (-r))=((-r:ℝ):ℂ)
    simp [hStart]
  · change conj (U.path b)=(b:ℂ)
    simp [hEnd]
  · intro q hq
    change (conj (U.path q)).im<0
    rw [Complex.conj_im]
    exact neg_neg_of_pos (hPos q hq)
  · intro q hq
    change (conj (U.path q)).re≤b
    rw [Complex.conj_re]
    exact hReal q hq

end
end AggarwalHuang
