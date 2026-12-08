import AggarwalHuang.DysonCappedFarRectangleBounds
import AggarwalHuang.DysonNegConjugateAscentArc
import AggarwalHuang.DysonArcPiecewiseVelocityBound
import AggarwalHuang.DysonGraphCountSourceReflection
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # True capped far arcs under source reflection and reversal of the radial parameter -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

private theorem negConj_hasDeriv (S : ℝ → ℂ) (hS : Differentiable ℝ S) (q : ℝ) :
    HasDerivAt (fun p => -conj (S (-p))) (conj (deriv S (-q))) q := by
  have hI := (hS (-q)).hasDerivAt.scomp q (hasDerivAt_neg q)
  have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt q hI).neg
  simpa only [Function.comp_def,Pi.neg_def,id_eq,mul_neg_one,map_neg,neg_neg,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,neg_mul,neg_smul,one_smul] using h

private theorem exists_right_native_capped_paths
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hD : Continuous (deriv S)) {r T : ℝ} (hRT : r ≤ T) :
    ∃ U : DysonContourArc r (T+1),U.path r=S r ∧ U.path (T+1)=((S T).re:ℂ) ∧
      (∀ q ∈ Icc r T,U.path q=S q) ∧
      ∀ q ∈ Icc T (T+1),U.path q=verticalLinePoint (S T).re
        (affineIntervalParameter (S T).im 0 T (T+1) q) := by
  have hT : T < T+1 := by linarith
  let L := c1DysonContourArc S hS hD r T
  let R := affineVerticalDysonContourArc (S T).re (S T).im 0 T (T+1) hT
  have hJoin : L.path T=R.path T := by
    simp only [L,R,affineVerticalDysonContourArc_path,affineIntervalParameter_left]
    exact (Complex.re_add_im (S T)).symm
  have hRight : HasDerivWithinAt R.path (R.velocity T) (Ioi T) T :=
    (hasDerivAt_affineVerticalDysonContourArc (S T).re (S T).im 0 T (T+1) hT ⟨le_rfl,hT.le⟩).hasDerivWithinAt
  let U := L.concatenate hRT hT.le R hJoin hRight
  have hL (q : ℝ) (hq : q ≤ T) : U.path q=S q := L.concatenate_path_left hRT hT.le R hJoin hRight hq
  have hR (q : ℝ) (hq : T ≤ q) : U.path q=verticalLinePoint (S T).re
      (affineIntervalParameter (S T).im 0 T (T+1) q) := L.concatenate_path_right hRT hT.le R hJoin hRight hq
  refine ⟨U,hL r hRT,?_,fun q hq => hL q hq.2,fun q hq => hR q hq.1⟩
  rw [hR (T+1) hT.le,affineIntervalParameter_right _ _ _ _ hT.ne]
  simp only [verticalLinePoint,Complex.ofReal_zero,zero_mul,add_zero]

private theorem exists_left_native_capped_paths
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hD : Continuous (deriv S)) {r T : ℝ} (hRT : r ≤ T) :
    ∃ U : DysonContourArc (-T-1) (-r),U.path (-T-1)=((S (-T)).re:ℂ) ∧ U.path (-r)=S (-r) ∧
      (∀ q ∈ Icc (-T-1) (-T),U.path q=verticalLinePoint (S (-T)).re
        (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)) ∧
      ∀ q ∈ Icc (-T) (-r),U.path q=S q := by
  have hT : -T-1 < -T := by linarith
  have hOrd : -T ≤ -r := neg_le_neg hRT
  let L := affineVerticalDysonContourArc (S (-T)).re 0 (S (-T)).im (-T-1) (-T) hT
  let R := c1DysonContourArc S hS hD (-T) (-r)
  have hJoin : L.path (-T)=R.path (-T) := by
    simp only [L,R,affineVerticalDysonContourArc_path,affineIntervalParameter_right _ _ _ _ hT.ne]
    exact Complex.re_add_im (S (-T))
  have hRight : HasDerivWithinAt R.path (R.velocity (-T)) (Ioi (-T)) (-T) :=
    (hS (-T)).hasDerivAt.hasDerivWithinAt
  let U := L.concatenate hT.le hOrd R hJoin hRight
  have hL (q : ℝ) (hq : q ≤ -T) : U.path q=verticalLinePoint (S (-T)).re
      (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q) := L.concatenate_path_left hT.le hOrd R hJoin hRight hq
  have hR (q : ℝ) (hq : -T ≤ q) : U.path q=S q := L.concatenate_path_right hT.le hOrd R hJoin hRight hq
  refine ⟨U,?_,hR (-r) hOrd,fun q hq => hL q hq.2,fun q hq => hR q hq.1⟩
  rw [hL (-T-1) hT.le,affineIntervalParameter_left]
  simp only [verticalLinePoint,Complex.ofReal_zero,zero_mul,add_zero]

private theorem cap_affine_reverse (h T q : ℝ) :
    affineIntervalParameter h 0 T (T+1) (-q)=affineIntervalParameter 0 h (-T-1) (-T) q := by
  unfold affineIntervalParameter
  rw [show T+1-T=1 by ring,show -T-(-T-1)=1 by ring]
  simp only [div_one]
  ring

private theorem vertical_neg_conj (U y : ℝ) : verticalLinePoint (-U) y= -conj (verticalLinePoint U y) := by
  unfold verticalLinePoint
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

theorem DysonRealCappedFarArcPair.exists_negConj_reversed
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hD : Continuous (deriv S))
    {GA GB : VerticalGraph} {r T : ℝ} (C : DysonRealCappedFarArcPair S GA GB r T) :
    let Sm := fun q => -conj (S (-q))
    ∃ Cm : DysonRealCappedFarArcPair Sm GA.negConj GB.negConj r T,
      (∀ q ∈ Icc (-T-1) (-r),Cm.leftArc.path q= -conj (C.rightArc.path (-q))) ∧
      (∀ q ∈ Icc r (T+1),Cm.rightArc.path q= -conj (C.leftArc.path (-q))) := by
  intro Sm
  have hSm : Differentiable ℝ Sm := fun q => (negConj_hasDeriv S hS q).differentiableAt
  have hDm : Continuous (deriv Sm) := by
    rw [show deriv Sm=(fun q => conj (deriv S (-q))) from funext fun q => (negConj_hasDeriv S hS q).deriv]
    exact Complex.continuous_conj.comp (hD.comp continuous_neg)
  obtain ⟨L,hLS,hLE,hLC,hLR⟩ := exists_left_native_capped_paths Sm hSm hDm C.order
  obtain ⟨R,hRS,hRE,hRR,hRC⟩ := exists_right_native_capped_paths Sm hSm hDm C.order
  have hLM (q : ℝ) (hq : q ∈ Icc (-T-1) (-r)) : L.path q= -conj (C.rightArc.path (-q)) := by
    by_cases hqT : q ≤ -T
    · rw [hLC q ⟨hq.1,hqT⟩,C.right_cap (-q) ⟨by linarith only [hqT],by linarith only [hq.1]⟩]
      simp only [Sm,neg_neg,Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im]
      rw [←cap_affine_reverse]
      exact vertical_neg_conj _ _
    · rw [hLR q ⟨le_of_not_ge hqT,hq.2⟩,
        C.right_radial (-q) ⟨by linarith only [hq.2],by linarith only [hqT]⟩]
  have hRM (q : ℝ) (hq : q ∈ Icc r (T+1)) : R.path q= -conj (C.leftArc.path (-q)) := by
    by_cases hqT : q ≤ T
    · rw [hRR q ⟨hq.1,hqT⟩,C.left_radial (-q) ⟨by linarith only [hqT],by linarith only [hq.1]⟩]
    · rw [hRC q ⟨le_of_not_ge hqT,hq.2⟩,
        C.left_cap (-q) ⟨by linarith only [hq.2],by linarith only [hqT]⟩]
      simp only [Sm,Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg]
      rw [←cap_affine_reverse (S (-T)).im T (-q),neg_neg]
      exact vertical_neg_conj _ _
  let Cm : DysonRealCappedFarArcPair Sm GA.negConj GB.negConj r T := {
    order := C.order
    leftArc := L
    rightArc := R
    left_start := hLS
    left_end := hLE
    right_start := hRS
    right_end := hRE
    left_data := by
      intro q hq
      have h := C.right_data (-q) ⟨by linarith only [hq.2],by linarith only [hq.1]⟩
      rw [hLM q hq]
      simp only [Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re,VerticalGraph.negConj_path]
      exact ⟨h.1,neg_lt_neg h.2.1,neg_lt_neg h.2.2⟩
    right_data := by
      intro q hq
      have h := C.left_data (-q) ⟨by linarith only [hq.2],by linarith only [hq.1]⟩
      rw [hRM q hq]
      simp only [Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re,VerticalGraph.negConj_path]
      exact ⟨h.1,neg_lt_neg h.2.1,neg_lt_neg h.2.2⟩
    left_cap := hLC
    left_radial := hLR
    right_radial := hRR
    right_cap := hRC }
  exact ⟨Cm,hLM,hRM⟩

private theorem hasDerivAt_path_of_piece {a b c d q : ℝ}
    (U : DysonContourArc a b) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (hPath : EqOn g U.path (Icc c d)) (hq : q ∈ Ioo a b) (hPiece : q ∈ Ioo c d) :
    HasDerivAt U.path (U.velocity q) q := by
  have hMem : ∀ᶠ y in 𝓝 q,y ∈ Icc c d := Icc_mem_nhds hPiece.1 hPiece.2
  have hEq : g =ᶠ[𝓝 q] U.path := hMem.mono (fun y hy => hPath hy)
  rw [U.velocity_eq_deriv_of_path_eqOn_piece g hg hPath hq hPiece]
  exact (hg q).hasDerivAt.congr_of_eventuallyEq hEq.symm

theorem DysonRealCappedFarArcPair.hasDerivAt_paths_off_joins
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (hS : Differentiable ℝ S) :
    (∀ q ∈ Ioo (-T-1) (-r),q ≠ -T → HasDerivAt C.leftArc.path (C.leftArc.velocity q) q) ∧
    (∀ q ∈ Ioo r (T+1),q ≠ T → HasDerivAt C.rightArc.path (C.rightArc.velocity q) q) := by
  let gL := fun q : ℝ => verticalLinePoint (S (-T)).re
    (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)
  let gR := fun q : ℝ => verticalLinePoint (S T).re
    (affineIntervalParameter (S T).im 0 T (T+1) q)
  have hGL : Differentiable ℝ gL := by
    have hA : ContDiff ℝ 1 (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T)) := by unfold affineIntervalParameter; fun_prop
    have h : ContDiff ℝ 1 gL := contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hA).mul contDiff_const)
    exact h.differentiable_one
  have hGR : Differentiable ℝ gR := by
    have hA : ContDiff ℝ 1 (affineIntervalParameter (S T).im 0 T (T+1)) := by unfold affineIntervalParameter; fun_prop
    have h : ContDiff ℝ 1 gR := contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hA).mul contDiff_const)
    exact h.differentiable_one
  constructor
  · intro q hq hqT
    by_cases h : q < -T
    · exact hasDerivAt_path_of_piece C.leftArc gL hGL (fun y hy => (C.left_cap y hy).symm)
        hq ⟨hq.1,h⟩
    · exact hasDerivAt_path_of_piece C.leftArc S hS (fun y hy => (C.left_radial y hy).symm)
        hq ⟨lt_of_le_of_ne (le_of_not_gt h) hqT.symm,hq.2⟩
  · intro q hq hqT
    by_cases h : q < T
    · exact hasDerivAt_path_of_piece C.rightArc S hS (fun y hy => (C.right_radial y hy).symm)
        hq ⟨hq.1,h⟩
    · exact hasDerivAt_path_of_piece C.rightArc gR hGR (fun y hy => (C.right_cap y hy).symm)
        hq ⟨lt_of_le_of_ne (le_of_not_gt h) hqT.symm,hq.2⟩

private theorem velocity_negConj_reverse_of_path_eq
    {a b c d q : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hP : ∀ y ∈ Icc a b,U.path y= -conj (V.path (-y)))
    (hq : q ∈ Ioo a b) (hV : HasDerivAt V.path (V.velocity (-q)) (-q)) :
    U.velocity q=conj (V.velocity (-q)) := by
  have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt q
    (hV.scomp q (hasDerivAt_neg q))).neg
  have hD : HasDerivAt (fun y => -conj (V.path (-y))) (conj (V.velocity (-q))) q := by
    simpa only [Function.comp_def,Pi.neg_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,neg_mul,map_neg,neg_neg,neg_smul,one_smul] using h
  have hMem : ∀ᶠ y in 𝓝 q,y ∈ Icc a b := Icc_mem_nhds hq.1 hq.2
  have hEq : U.path =ᶠ[𝓝 q] (fun y => -conj (V.path (-y))) := hMem.mono (fun y hy => hP y hy)
  have hUD := hD.congr_of_eventuallyEq hEq
  have hEqD := UniqueDiffWithinAt.eq_deriv (Ioi q) (uniqueDiffWithinAt_Ioi q)
    hUD.hasDerivWithinAt (U.hasDerivWithinAt_path q hq)
  exact hEqD.symm

theorem DysonRealCappedFarArcPair.ae_velocity_negConj_reversed
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (hS : Differentiable ℝ S)
    (Cm : DysonRealCappedFarArcPair (fun q => -conj (S (-q))) GA.negConj GB.negConj r T)
    (hL : ∀ q ∈ Icc (-T-1) (-r),Cm.leftArc.path q= -conj (C.rightArc.path (-q)))
    (hR : ∀ q ∈ Icc r (T+1),Cm.rightArc.path q= -conj (C.leftArc.path (-q))) :
    (∀ᵐ q : ℝ ∂volume.restrict (Icc (-T-1) (-r)),
      Cm.leftArc.velocity q=conj (C.rightArc.velocity (-q))) ∧
    (∀ᵐ q : ℝ ∂volume.restrict (Icc r (T+1)),
      Cm.rightArc.velocity q=conj (C.leftArc.velocity (-q))) := by
  have hNo (x : ℝ) : ∀ᵐ q : ℝ ∂volume,q ≠ x := ae_iff.mpr (by simp)
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (hNo (-T-1)),
      ae_restrict_of_ae (hNo (-r)),ae_restrict_of_ae (hNo (-T))] with q hq hqa hqb hqc
    have hqi : q ∈ Ioo (-T-1) (-r) := ⟨lt_of_le_of_ne hq.1 hqa.symm,lt_of_le_of_ne hq.2 hqb⟩
    apply velocity_negConj_reverse_of_path_eq Cm.leftArc C.rightArc hL hqi
    exact C.hasDerivAt_paths_off_joins hS |>.2 (-q) ⟨by linarith only [hqi.2],by linarith only [hqi.1]⟩
      (by intro h; apply hqc; linarith only [h])
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (hNo r),
      ae_restrict_of_ae (hNo (T+1)),ae_restrict_of_ae (hNo T)] with q hq hqa hqb hqc
    have hqi : q ∈ Ioo r (T+1) := ⟨lt_of_le_of_ne hq.1 hqa.symm,lt_of_le_of_ne hq.2 hqb⟩
    apply velocity_negConj_reverse_of_path_eq Cm.rightArc C.leftArc hR hqi
    exact C.hasDerivAt_paths_off_joins hS |>.1 (-q) ⟨by linarith only [hqi.2],by linarith only [hqi.1]⟩
      (by intro h; apply hqc; linarith only [h])

end
end AggarwalHuang
