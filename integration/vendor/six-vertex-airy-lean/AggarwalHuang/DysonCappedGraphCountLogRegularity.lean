import AggarwalHuang.DysonGraphCountIntegrandContinuity
import AggarwalHuang.DysonGraphCountCauchyReciprocity
import AggarwalHuang.DysonArcPrincipalLogSubIntegrability
import AggarwalHuang.DysonCappedFarRectangleBounds

/-! # Actual capped source avoidance supplies the qualitative endpoint-log L1 -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes {n : ℕ}
    (x : Fin n→ℝ) {t : ℝ} (ht : 0<t) (E : ℝ) (G : VerticalGraph) {B M a b : ℝ}
    (hB : ∀y,|(G.path y).re|≤B) (hV : AEStronglyMeasurable G.velocity volume)
    (hM : ∀y,‖G.velocity y‖≤M) (hR : ∀y,G.path (-y)=conj (G.path y))
    (U : DysonContourArc a b)
    (hNodes : ∀q∈Icc a b,∀i,U.path q≠(x i:ℂ))
    (hSep : ∀q∈Icc a b,(G.path (U.path q).im).re≠(U.path q).re) (e : Bool) :
    ContinuousOn (dysonGraphCountIntegrand x t E G) ((if e then U.conjugate else U).path '' Icc a b) := by
  rintro z ⟨q,hq,rfl⟩
  apply (continuousAt_dysonGraphCountIntegrand_of_separated x ht E G hB hV hM ?_ ?_).continuousWithinAt
  · apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    cases e
    · exact hNodes q hq i he
    · apply hNodes q hq i
      have h:=congrArg conj he
      simpa only [if_true,DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using h
  · cases e
    · exact hSep q hq
    · simpa only [if_true,DysonContourArc.conjugate,Complex.conj_im,Complex.conj_re,hR] using hSep q hq

theorem DysonRealCappedFarArcPair.signed_left_real_point {S : ℝ→ℂ}
    {GA GB : VerticalGraph} {r T q : ℝ} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hUpper : ∀p,0<(S p).im) (hq : q∈Icc (-T-1) (-r)) (e : Bool)
    (hIm : ((if e then C.leftArc.conjugate else C.leftArc).path q).im=0) :
    ((if e then C.leftArc.conjugate else C.leftArc).path q).re=(S (-T)).re := by
  have hi : (C.leftArc.path q).im=0 := by
    cases e
    · exact hIm
    · change -(C.leftArc.path q).im=0 at hIm
      linarith only [hIm]
  have hRe : (C.leftArc.path q).re=(S (-T)).re := by
    by_cases hqT : q≤ -T
    · rw [C.left_cap q ⟨hq.1,hqT⟩]
      simp only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
        Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    · have hh:=hUpper q
      rw [C.left_radial q ⟨le_of_not_ge hqT,hq.2⟩] at hi
      exact (hh.ne' hi).elim
  cases e <;> exact hRe

theorem norm_complex_log_conj (z : ℂ) : ‖Complex.log (conj z)‖=‖Complex.log z‖ := by
  rw [Complex.log_conj_eq_ite]
  split_ifs <;> simp only [Complex.norm_conj]

end
end AggarwalHuang
