import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Basic

/-! # The derivative form of Schwarz's lemma for a half-plane -/
namespace AggarwalHuang
open Set Metric Complex
open scoped ComplexConjugate
noncomputable section

lemma norm_sub_lt_norm_add_conj_of_re_product_pos {a b : ℂ} (h : 0 < a.re*b.re) :
    ‖a-b‖ < ‖a+conj b‖ := by
  have hSq : ‖a+conj b‖^2-‖a-b‖^2=4*a.re*b.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.conj_re,
      Complex.add_im,Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  nlinarith [norm_nonneg (a-b),norm_nonneg (a+conj b)]

theorem leftHalfPlane_derivative_bound_on_ball {L : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hL : DifferentiableOn ℂ L (ball c R))
    (hLeft : ∀ w ∈ ball c R,(L w).re < 0) :
    R*‖deriv L c‖ ≤ -2*(L c).re := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hLc := hLeft c hc
  let T (w : ℂ) := (L w-L c)/(L w+conj (L c))
  have hDen (w : ℂ) (hw : w ∈ ball c R) : L w+conj (L c) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at hr
    linarith [hLeft w hw]
  have hT : DifferentiableOn ℂ T (ball c R) :=
    (hL.sub_const (L c)).div (hL.add_const (conj (L c))) hDen
  have hTc : T c=0 := by simp [T]
  have hMap : MapsTo T (ball c R) (ball (T c) 1) := by
    intro w hw
    rw [hTc,Metric.mem_ball,dist_zero_right,norm_div]
    apply (div_lt_one (norm_pos_iff.mpr (hDen w hw))).mpr
    exact norm_sub_lt_norm_add_conj_of_re_product_pos (mul_pos_of_neg_of_neg (hLeft w hw) hLc)
  have hBound := Complex.norm_deriv_le_div_of_mapsTo_ball hT (hMap.mono_right ball_subset_closedBall) hR
  have hD := (hL.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt
  have hDT : HasDerivAt T (deriv L c/(L c+conj (L c))) c := by
    convert (hD.sub_const (L c)).div (hD.add_const (conj (L c))) (hDen c hc) using 1
    simp only [sub_self,zero_mul,sub_zero]
    field_simp [hDen c hc]
  rw [hDT.deriv,norm_div] at hBound
  have hNorm : ‖L c+conj (L c)‖= -2*(L c).re := by
    rw [Complex.add_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : 2*(L c).re < 0)]
    ring
  rw [hNorm] at hBound
  have h := (div_le_div_iff₀ (by linarith : 0 < -2*(L c).re) hR).mp hBound
  nlinarith

end
end AggarwalHuang
