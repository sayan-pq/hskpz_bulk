import AggarwalHuang.DysonPairDescentGraph

/-!
# Uniform separation away from the two saddle crossings
-/

namespace AggarwalHuang

open Set Complex

noncomputable section

private theorem abs_re_diff_le (w z : ℂ) : |w.re-z.re|≤‖w-z‖ := by
  simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w-z)
private theorem abs_im_diff_le (w z : ℂ) : |w.im-z.im|≤‖w-z‖ := by
  simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w-z)

/-- The vertical tail is uniformly separated from every part of the
enclosing contour, using its straight right-hand geometry. -/
theorem dysonPairDescent_far_separation {u v a : ℝ} (hv : v≤(1/16:ℝ))
    (ha : (1/8:ℝ)≤|a|) (z : ℂ)
    (hz : z.re≤u+v/2-1/32 ∨ |z.im|≤(1/16:ℝ)) :
    (1/32:ℝ)≤‖(dysonPairDescentGraph u v).path a-z‖ := by
  let w := (dysonPairDescentGraph u v).path a
  have hRe : w.re=u+1/16-v/2 := by
    simp only [w,dysonPairDescentGraph,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
      zero_mul,sub_self,add_zero,dysonPairDescentReal_eq_constant ha]
  have hIm : w.im=a := (dysonPairDescentGraph u v).im_path a
  rcases hz with hz | hz
  · have h := (le_abs_self (w.re-z.re)).trans (abs_re_diff_le w z)
    rw [hRe] at h
    linarith only [h,hz,hv]
  · have h := abs_im_diff_le w z
    rw [hIm] at h
    have hReverse : |a|-|z.im|≤|a-z.im| := by
      have hA := abs_add_le (a-z.im) z.im
      rw [sub_add_cancel] at hA
      linarith only [hA]
    linarith only [h,hReverse,ha,hz]

/-- The compact descent segment is uniformly separated from the
circular completion of the ascent contour. -/
theorem dysonPairDescent_circle_separation {u v a s : ℝ} (hu : (49/50:ℝ)≤u)
    (hv : v≤(1/16:ℝ)) (ha : |a|≤(1/8:ℝ)) (hS : s=u-1/16+v/2) (hs : 0<s)
    (z : ℂ) (hRe : z.re≤s) (hCircle : z.re^2+z.im^2=s^2+(1/8:ℝ)^2) :
    (1/32:ℝ)≤‖(dysonPairDescentGraph u v).path a-z‖ := by
  let w := (dysonPairDescentGraph u v).path a
  have hWR : w.re=u+(|a|-v)/2 := by
    simp only [w,dysonPairDescentGraph,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
      zero_mul,sub_self,add_zero,dysonPairDescentReal_eq_tilted ha]
  have hWI : w.im=a := (dysonPairDescentGraph u v).im_path a
  by_cases hZ : z.re≤0
  · have h := (le_abs_self (w.re-z.re)).trans (abs_re_diff_le w z)
    rw [hWR] at h
    linarith only [h,hu,hv,hZ,abs_nonneg a]
  have hZpos : 0≤z.re := (lt_of_not_ge hZ).le
  have hAbsIm : (1/8:ℝ)≤|z.im| := by
    have hSq := pow_le_pow_left₀ hZpos hRe 2
    nlinarith only [hCircle,hSq,sq_abs z.im,abs_nonneg z.im]
  by_cases hA : |a|≤(3/32:ℝ)
  · have hTri := abs_add_le (z.im-a) a
    rw [sub_add_cancel] at hTri
    have h := abs_im_diff_le w z
    rw [hWI,abs_sub_comm] at h
    linarith only [hAbsIm,hA,hTri,h]
  · have hA' : (3/32:ℝ)≤|a| := (lt_of_not_ge hA).le
    have h := (le_abs_self (w.re-z.re)).trans (abs_re_diff_le w z)
    rw [hWR] at h
    rw [hS] at hRe
    linarith only [h,hA',hRe,hv]

end
end AggarwalHuang
