import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancelling a vertical saddle distance against a circle pole

A circle through the conjugate saddle points controls the vertical
distance to their heights by the distance to any point on the circle.
-/

namespace AggarwalHuang

open Complex

theorem abs_abs_sub_saddleHeight_mul_le_circle_distance
    {u v r a : ℝ} (hv : 0 < v) (hSaddle : u^2+v^2=r^2)
    (z : ℂ) (hz : ‖z‖=r) :
    v*|(|a|-v)| ≤ (v+2*r)*‖((u:ℂ)+(a:ℂ)*I)-z‖ := by
  have hr : 0 ≤ r := hz ▸ norm_nonneg z
  have hNorm : z.re^2+z.im^2=r^2 := by
    have h := Complex.sq_norm z
    rw [hz] at h
    simpa only [Complex.normSq_apply,pow_two] using h.symm
  have hu : |u| ≤ r := (sq_le_sq₀ (abs_nonneg u) hr).mp (by
    rw [sq_abs]
    nlinarith only [hSaddle,sq_nonneg v])
  have hzRe : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans_eq hz
  have hSum : |u+z.re| ≤ 2*r := (abs_add_le u z.re).trans (by linarith only [hu,hzRe])
  have hProduct : |z.im^2-v^2|=|u-z.re| * |u+z.re| := by
    rw [←abs_mul]
    congr 1
    nlinarith only [hNorm,hSaddle]
  have hHeight : v*|(|z.im|-v)| ≤ 2*r*|u-z.re| := by
    calc
      _ ≤ (|z.im|+v)*|(|z.im|-v)| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
      _ = |z.im^2-v^2| := by
        rw [←abs_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg z.im) hv),←abs_mul]
        congr 1
        nlinarith only [sq_abs z.im]
      _ = |u-z.re| * |u+z.re| := hProduct
      _ ≤ |u-z.re| * (2*r) := mul_le_mul_of_nonneg_left hSum (abs_nonneg _)
      _ = _ := by ring
  let d := ‖((u:ℂ)+(a:ℂ)*I)-z‖
  have hReal : |u-z.re| ≤ d := by
    simpa only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] using
      Complex.abs_re_le_norm (((u:ℂ)+(a:ℂ)*I)-z)
  have hImag : |a-z.im| ≤ d := by
    simpa only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,add_zero,zero_add] using
      Complex.abs_im_le_norm (((u:ℂ)+(a:ℂ)*I)-z)
  have hTriangle : |(|a|-v)| ≤ |a-z.im|+|(|z.im|-v)| :=
    (abs_sub_le |a| |z.im| v).trans (add_le_add_left (abs_abs_sub_abs_le_abs_sub a z.im) _)
  calc
    _ ≤ v*(|a-z.im|+|(|z.im|-v)|) := mul_le_mul_of_nonneg_left hTriangle hv.le
    _ = v*|a-z.im|+v*|(|z.im|-v)| := by ring
    _ ≤ v*d+2*r*|u-z.re| := add_le_add
      (mul_le_mul_of_nonneg_left hImag hv.le) hHeight
    _ ≤ v*d+2*r*d := add_le_add_right (mul_le_mul_of_nonneg_left hReal (by positivity)) _
    _ = _ := by ring

theorem abs_abs_sub_saddleHeight_le_circle_distance
    {u v r a : ℝ} (hv : 0 < v) (hSaddle : u^2+v^2=r^2)
    (z : ℂ) (hz : ‖z‖=r) :
    |(|a|-v)| ≤ (1+2*r/v)*‖((u:ℂ)+(a:ℂ)*I)-z‖ := by
  apply (mul_le_mul_iff_right₀ hv).mp
  have h := abs_abs_sub_saddleHeight_mul_le_circle_distance (a:=a) hv hSaddle z hz
  have hEq : v*((1+2*r/v)*‖((u:ℂ)+(a:ℂ)*I)-z‖) =
      (v+2*r)*‖((u:ℂ)+(a:ℂ)*I)-z‖ := by
    field_simp
  rw [hEq]
  exact h

end AggarwalHuang
