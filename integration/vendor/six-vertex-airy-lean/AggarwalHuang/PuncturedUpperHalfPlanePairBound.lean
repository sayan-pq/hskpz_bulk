import AggarwalHuang.PuncturedUpperHalfPlaneDerivative

/-!
# Pairing the two punctured-half-plane derivative estimates

The exact squared-distance gap absorbs the apparent inverse-height
singularity and leaves only a squared logarithmic factor.
-/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section

lemma log_ratio_square_le_square_gap {d D : ℝ} (hd : 0 < d) (hD : d ≤ D) :
    d^2*(Real.log (D/d))^2 ≤ D^2-d^2 := by
  have hu : 1 ≤ D/d := (le_div_iff₀ hd).mpr (by simpa using hD)
  have hLog : 0 ≤ Real.log (D/d) := Real.log_nonneg hu
  have hUpper := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hu)
  have hSq : (Real.log (D/d))^2 ≤ (D/d)^2-1 := by
    have h := (sq_le_sq₀ hLog (sub_nonneg.mpr hu)).mpr hUpper
    nlinarith
  have h := mul_le_mul_of_nonneg_left hSq (sq_nonneg d)
  have hEq : d^2*((D/d)^2-1)=D^2-d^2 := by field_simp
  exact h.trans_eq hEq

lemma punctured_pair_scalar_bound {d D h k X Y : ℝ}
    (hd : 0 < d) (hD : 0 < D) (hh : 0 < h) (hk : 0 < k)
    (hGap : D^2-d^2=4*h*k) (_hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hX : X*(2*h)/(d*D) ≤ 2*Real.log (D/d))
    (hY : Y*(2*k)/(d*D) ≤ 2*Real.log (D/d)) :
    X*Y/d^2 ≤ 4*(1+(Real.log (D/d))^2) := by
  let L := Real.log (D/d)
  have hdD : d ≤ D := by nlinarith [mul_pos hh hk]
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hd).mpr (by simpa using hdD))
  have hXh : X*h ≤ L*(d*D) := by
    have H := (div_le_iff₀ (mul_pos hd hD)).mp hX
    change X*(2*h) ≤ 2*L*(d*D) at H
    nlinarith
  have hYk : Y*k ≤ L*(d*D) := by
    have H := (div_le_iff₀ (mul_pos hd hD)).mp hY
    change Y*(2*k) ≤ 2*L*(d*D) at H
    nlinarith
  have hProduct : (X*Y)*(h*k) ≤ d^2*(D^2*L^2) := by
    have H := mul_le_mul hXh hYk (mul_nonneg hY0 hk.le)
      (mul_nonneg hL (mul_pos hd hD).le)
    convert H using 1 <;> ring
  have hLog := log_ratio_square_le_square_gap hd hdD
  change d^2*L^2 ≤ D^2-d^2 at hLog
  have hUpper : D^2*L^2 ≤ (4*h*k)*(1+L^2) := by
    calc
      D^2*L^2=(D^2-d^2)*L^2+d^2*L^2 := by ring
      _ ≤ (D^2-d^2)*L^2+(D^2-d^2) := add_le_add_right hLog _
      _ = _ := by rw [hGap];ring
  have hScaled := hProduct.trans (mul_le_mul_of_nonneg_left hUpper (sq_nonneg d))
  have hFinal : X*Y ≤ 4*(1+L^2)*d^2 := by
    apply le_of_mul_le_mul_right ?_ (mul_pos hh hk)
    exact hScaled.trans_eq (by ring)
  exact (div_le_iff₀ (sq_pos_of_pos hd)).mpr hFinal

lemma upperHalfPlane_norm_square_gap (w z : ℂ) :
    ‖w-conj z‖^2-‖w-z‖^2=4*w.im*z.im := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im]
  ring

/-- Two genuine punctured-half-plane derivative inequalities imply a
source-independent pair bound with the exact constant four. -/
theorem puncturedUpperHalfPlane_pair_bound {w z a b : ℂ} {R S : ℝ}
    (hw : 0 < w.im) (hz : 0 < z.im) (hNe : w ≠ z) (hR : 0 < R) (hS : 0 < S)
    (hA : R*‖a‖*(2*z.im)/(‖w-z‖*‖w-conj z‖) ≤
      2*Real.log (‖w-conj z‖/‖w-z‖))
    (hB : S*‖b‖*(2*w.im)/(‖w-z‖*‖w-conj z‖) ≤
      2*Real.log (‖w-conj z‖/‖w-z‖)) :
    R*S*‖a‖*‖b‖/‖w-z‖^2 ≤
      4*(1+(Real.log (‖w-conj z‖/‖w-z‖))^2) := by
  have hd : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
  have hD : 0 < ‖w-conj z‖ := hd.trans (norm_sub_lt_norm_sub_conj_of_im_pos hw hz)
  have hGap : ‖w-conj z‖^2-‖w-z‖^2=4*z.im*w.im := by
    rw [upperHalfPlane_norm_square_gap]
    ring
  have h := punctured_pair_scalar_bound hd hD hz hw hGap
    (mul_nonneg hR.le (norm_nonneg a)) (mul_nonneg hS.le (norm_nonneg b)) hA hB
  convert h using 1; ring

end
end AggarwalHuang
