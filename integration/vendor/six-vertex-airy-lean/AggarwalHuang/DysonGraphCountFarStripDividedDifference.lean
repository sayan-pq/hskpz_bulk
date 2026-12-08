import AggarwalHuang.DysonGraphCountFarStripDecay
import AggarwalHuang.DysonLeftGraphCountHolomorphic

/-! # Gaussian bounds on the count divided difference in the closing strip -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_dslope_dyson_graph_count_le_far_left_gaussian {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A D : ℝ)
    (hX : ∀ i, |x i| ≤ A) (hDA : A+1 ≤ D) (hDE : 2*|E| ≤ D) (hD : 4 ≤ D)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ y, |(G.path y).re| ≤ B)
    (hV : AEStronglyMeasurable G.velocity volume) (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hDB : B+1 ≤ D) {z w : ℂ}
    (hz : z.re ≤ -D-1 ∧ |z.im| ≤ 1/2) (hw : w.re ≤ -D-1 ∧ |w.im| ≤ 1/2) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    let C := ∫ y : ℝ, ‖G.velocity y*deriv F (G.path y)‖
    ‖dslope (dysonGraphCountIntegrand x t E G) z w‖ ≤ 2*C*Real.exp (-D^2/(16*t)) := by
  intro F C
  let H := dysonGraphCountIntegrand x t E G
  let U : Set ℂ := {a | a.re < -max A B}
  let S : Set ℂ := {a | a.re ≤ -D-1 ∧ |a.im| ≤ 1/2}
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hU : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hF : Differentiable ℂ F := differentiable_gaussianInverseHeatIntegrand _ _ _
  have hRight (a : ℂ) (ha : a ∈ U) : a.re < 0 := by
    change a.re < -max A B at ha
    linarith only [ha,le_max_right A B,hB0]
  have hFne (a : ℂ) (ha : a ∈ U) : F a ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    have h := congrArg Complex.re he
    rw [Complex.ofReal_re] at h
    change a.re < -max A B at ha
    linarith only [h,ha,hX i,neg_le_abs (x i),le_max_left A B]
  have hHD : DifferentiableOn ℂ H U := by
    have hOne : DifferentiableOn ℂ (fun _ : ℂ => I) U := differentiableOn_const I
    have hQ : DifferentiableOn ℂ (fun a => I*dysonVerticalCountKernel x t E 0 a) U :=
      hOne.mul ((hF.differentiableOn.inv hFne).mul
        ((differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E 0).mono hRight))
    apply hQ.congr
    intro a ha
    apply dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E 0 G hB hV hM _ (hRight a ha)
    change a.re < -max A B at ha
    linarith only [ha,le_max_right A B,hB a.im,neg_le_abs (G.path a.im).re]
  have hPoint (a : ℂ) (ha : a.re ≤ -D) (haI : |a.im| ≤ 1) :
      ‖H a‖ ≤ C*Real.exp (-D^2/(16*t)) := by
    have hAbs : D ≤ |a.re| := by linarith only [ha,neg_le_abs a.re]
    have hGap : 1 ≤ |a.re|-B := by linarith only [hAbs,hDB]
    have hStrip := norm_dyson_graph_count_reflected_far_strip_le_gaussian x ht E a.re A a.im
      hX (hDA.trans hAbs) (hDE.trans hAbs) (hD.trans hAbs) haI G hB hV hM
      (by linarith only [hGap]) false
    simp only [dysonConjugateIf,Bool.false_eq_true,if_false] at hStrip
    rw [norm_mul,Complex.norm_I,one_mul,
      show verticalLinePoint a.re a.im=a from Complex.re_add_im _] at hStrip
    change ‖H a‖ ≤ C*Real.exp (-a.re^2/(16*t))/(|a.re|-B) at hStrip
    have hSq : D^2 ≤ a.re^2 := by
      rw [←sq_abs a.re]
      exact (sq_le_sq₀ (by linarith only [hD]) (abs_nonneg _)).mpr hAbs
    have hExp := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hSq) (by positivity : 0 ≤ 16*t))
    have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
    exact (hStrip.trans (div_le_self (by positivity) hGap)).trans (mul_le_mul_of_nonneg_left hExp hC)
  have hHD' (a : ℂ) (ha : a ∈ S) : ‖deriv H a‖ ≤ 2*C*Real.exp (-D^2/(16*t)) := by
    have ballGeom (b : ℂ) (hb : b ∈ closedBall a (1/2)) : b.re ≤ -D ∧ |b.im| ≤ 1 := by
      have hNorm : ‖b-a‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hb
      have hRe := (Complex.abs_re_le_norm (b-a)).trans hNorm
      have hIm := (Complex.abs_im_le_norm (b-a)).trans hNorm
      rw [Complex.sub_re] at hRe
      rw [Complex.sub_im] at hIm
      have hi := abs_add_le (b.im-a.im) a.im
      rw [sub_add_cancel] at hi
      exact ⟨by linarith only [ha.1,(abs_le.mp hRe).2],by linarith only [hi,hIm,ha.2]⟩
    have hSub : closedBall a (1/2) ⊆ U := by
      intro b hb
      change b.re < -max A B
      have hDmax := max_le hDA hDB
      have hEq : max (A+1) (B+1)=max A B+1 := (max_add_add_right A B 1)
      rw [hEq] at hDmax
      linarith only [(ballGeom b hb).1,hDmax]
    have hR := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (show 0 < (1/2:ℝ) by norm_num)
      (hHD.diffContOnCl_ball hSub) (fun b hb => hPoint b (ballGeom b (sphere_subset_closedBall hb)).1
        (ballGeom b (sphere_subset_closedBall hb)).2)
    exact hR.trans_eq (by ring)
  have hS : Convex ℝ S := by
    have hPre : Convex ℝ ((Complex.reCLM ⁻¹' Iic (-D-1)) ∩
        (Complex.imCLM ⁻¹' Icc (-(1/2):ℝ) (1/2))) :=
      ((convex_Iic (-D-1)).linear_preimage Complex.reCLM.toLinearMap).inter
        ((convex_Icc (-(1/2):ℝ) (1/2)).linear_preimage Complex.imCLM.toLinearMap)
    convert hPre using 1
    ext a
    exact and_congr_right' abs_le
  have hHas (a : ℂ) (ha : a ∈ S) : HasDerivWithinAt H (deriv H a) S a := by
    have hUa : a ∈ U := by
      change a.re < -max A B
      rcases le_total A B with h | h
      · rw [max_eq_right h]; linarith only [ha.1,hDB]
      · rw [max_eq_left h]; linarith only [ha.1,hDA]
    exact (hHD a hUa).differentiableAt (hU.mem_nhds hUa) |>.hasDerivAt.hasDerivWithinAt
  by_cases hEq : w=z
  · subst w
    rw [dslope_same]
    exact hHD' z hz
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hHas hHD' hS hz hw
    rw [dslope_of_ne _ hEq,slope_def_field,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hEq))).mpr h

end
end AggarwalHuang
