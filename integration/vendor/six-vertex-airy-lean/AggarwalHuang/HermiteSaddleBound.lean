import AggarwalHuang.HermiteSaddlePhase

/-!
# Bounds on the real part of the Hermite saddle phase
-/

namespace AggarwalHuang

open Complex Filter Set

noncomputable section

private theorem re_hermiteCircle (r θ : ℝ) :
    (((r:ℝ):ℂ)*Complex.exp ((θ:ℂ)*I)).re = r*Real.cos θ := by
  rw [Complex.mul_re,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  simp

private theorem re_sq_hermiteCircle (r θ : ℝ) :
    ((((r:ℝ):ℂ)*Complex.exp ((θ:ℂ)*I))^2).re = r^2*Real.cos (2*θ) := by
  rw [mul_pow,← Complex.exp_nat_mul]
  push_cast
  rw [show (2:ℂ)*((θ:ℂ)*I)=(((2*θ:ℝ):ℂ)*I) by push_cast; ring]
  rw [← Complex.ofReal_pow,re_hermiteCircle]

/-- The radial shift makes the decrease from angle zero at least
quadratic. This identity gives its exact quadratic coefficient. -/
theorem hermiteSaddlePhase_re (h u v : ℝ) :
    (hermiteSaddlePhase h u v).re =
      (-h-h^2/2-Real.log (1-h)-u*h^3) -
        ((1-h)*(2*h+u*h^2)*(1-Real.cos (h*v)) +
          (1-h)^2*(1-Real.cos (h*v))^2) := by
  let θ := h*v
  let r := 1-h
  let w : ℂ := ((r:ℂ)*Complex.exp ((θ:ℂ)*I))
  have hw := re_hermiteCircle r θ
  have hw2 := re_sq_hermiteCircle r θ
  have J : (((h:ℂ)*(v:ℂ)*I)).re = 0 := by simp [Complex.mul_re,Complex.mul_im]
  unfold hermiteSaddlePhase
  change (2*(w-1)-(w^2-1)/2-(h:ℂ)*(v:ℂ)*I-(Real.log (1-h):ℂ)+
      (u:ℂ)*(h:ℂ)^2*(w-1)).re = _
  have he : (u:ℂ)*(h:ℂ)^2 = (((u*h^2:ℝ):ℂ)) := by push_cast; rfl
  rw [he]
  simp only [Complex.add_re,Complex.sub_re,J,Complex.ofReal_re]
  have h1 : ((2:ℂ)*(w-1)).re = 2*(w.re-1) := by simp [Complex.mul_re]
  have h2 : ((w^2-1)/2).re = ((w^2).re-1)/2 := by
    rw [div_eq_mul_inv]
    simp [Complex.mul_re,Complex.inv_re,Complex.inv_im,Complex.normSq,div_eq_mul_inv]
  have h3 : ((((u*h^2:ℝ):ℂ))*(w-1)).re = u*h^2*(w.re-1) := by simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.one_re,zero_mul,sub_zero]
  rw [h1,h2,h3,hw,hw2]
  unfold r
  rw [Real.cos_two_mul]
  dsimp only [θ]
  ring

private theorem one_sub_cos_lower_on_pi {t : ℝ} (ht : |t| ≤ Real.pi) :
    2/(Real.pi^2)*t^2 ≤ 1-Real.cos t := by
  have hT : |t|/2 ∈ Icc (0:ℝ) (Real.pi/2) := by
    exact ⟨by positivity, div_le_div_of_nonneg_right ht (by norm_num)⟩
  have hSin : |t|/Real.pi ≤ Real.sin (|t|/2) := by
    have h := Real.mul_le_sin hT.1 hT.2
    convert h using 1
    ring
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ |t|/Real.pi) hSin 2
  rw [div_pow,sq_abs] at hSq
  have hCos : Real.cos |t| = Real.cos t := by
    rcases le_or_gt 0 t with hp|hp
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg hp,Real.cos_neg]
  have hCosEq : Real.cos |t| = Real.cos (|t|/2)^2-Real.sin (|t|/2)^2 := by
    nth_rw 1 [show |t| = 2*(|t|/2) by ring]
    rw [Real.cos_two_mul']
  rw [← hCos,hCosEq,div_mul_eq_mul_div,show 2*t^2/Real.pi^2 = 2*(t^2/Real.pi^2) by ring]
  nlinarith only [hSq,Real.sin_sq_add_cos_sq (|t|/2)]

/-- A fixed Gaussian envelope after the saddle time change. -/
theorem hermiteSaddlePhase_gaussian_bound {h u v : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1/2) (hu : -1 ≤ u*h) (ht : |h*v| ≤ Real.pi) :
    ‖Complex.exp (hermiteSaddlePhase h u v / (h:ℂ)^3)‖ ≤
      Real.exp (3-u - v^2/(Real.pi^2)) := by
  rw [Complex.norm_exp,div_eq_mul_inv,← Complex.ofReal_pow,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hermiteSaddlePhase_re]
  apply Real.exp_le_exp.mpr
  have hH3 : 0 < h^3 := pow_pos hh _
  have hC : (1-h)*(2*h+u*h^2) ≥ h/2 := by
    have hA : h ≤ 2*h+u*h^2 := by nlinarith only [mul_le_mul_of_nonneg_right hu hh.le]
    have hB : 1/2 ≤ 1-h := by linarith only [hh']
    exact (by nlinarith only [mul_le_mul hB hA hh.le (show 0 ≤ 1-h by linarith only [hh'])])
  have hCos : 0 ≤ 1-Real.cos (h*v) := sub_nonneg.mpr (Real.cos_le_one _)
  have hDrop : h^3*(v^2/(Real.pi^2)) ≤
      (1-h)*(2*h+u*h^2)*(1-Real.cos (h*v)) +
        (1-h)^2*(1-Real.cos (h*v))^2 := by
    have hA := mul_le_mul_of_nonneg_right hC hCos
    have hB := mul_le_mul_of_nonneg_left (one_sub_cos_lower_on_pi ht)
      (show 0 ≤ h/2 by positivity)
    have hE : h/2*(2/(Real.pi^2)*(h*v)^2) = h^3*(v^2/(Real.pi^2)) := by ring
    rw [hE] at hB
    exact (hB.trans hA).trans (le_add_of_nonneg_right (by positivity))
  have hLog := log_one_sub_cubic_remainder (by rwa [abs_of_pos hh])
  rw [abs_of_pos hh] at hLog
  have hBack : -h-h^2/2-Real.log (1-h) ≤ 3*h^3 := by
    have hLo := (abs_le.mp hLog).1
    have hh4 : h^4 ≤ (1/2)*h^3 := by
      rw [pow_succ]
      simpa only [mul_comm (h^3) (1/2)] using mul_le_mul_of_nonneg_left hh' hH3.le
    nlinarith only [hLo,hh4,hH3.le]
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ hH3).mpr
  nlinarith only [hBack,hDrop]

end

end AggarwalHuang
