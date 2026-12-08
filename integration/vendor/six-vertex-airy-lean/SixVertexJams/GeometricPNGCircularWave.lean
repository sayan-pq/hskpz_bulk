import SixVertexJams.GeometricPNGContourScaling

/-! # Exact logarithmic parametrization of the geometric contour wave -/

namespace SixVertexJams.GeometricLPP

noncomputable section

/-- Homogeneous contour factor with its value at the radial saddle
removed. The side lengths are the two rectangular endpoint coordinates. -/
def pngCircularWave (a : ℝ) (p q : ℕ) (x : ℤ) (z : ℂ) : ℂ :=
  (1 - (a : ℂ))^((q : ℤ) - p) * z^(-x) *
    ((1 - (a : ℂ) / z)^p / (1 - (a : ℂ) * z)^q)

private theorem exp_pngLog_eq {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : a * Real.exp w.re < 1) :
    Complex.exp (pngLog a w) = 1 - (a : ℂ) * Complex.exp w := by
  apply Complex.exp_log
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_exp] at he
  linarith

theorem exp_pngPhase_eq_pngCircularWave {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {w : ℂ} (hp : a * Real.exp w.re < 1) (hq : a * Real.exp (-w.re) < 1)
    (p q : ℕ) (x : ℤ) :
    Complex.exp (pngPhase a (((p : ℝ) + q)/2) (((p : ℝ) - q)/2) (x : ℝ) w) =
      pngCircularWave a p q x (Complex.exp w) := by
  have hz : a * Real.exp (0 : ℂ).re < 1 := by simpa using ha'
  have hm : a * Real.exp (-w).re < 1 := by simpa only [Complex.neg_re] using hq
  have hP : pngPhase a (((p : ℝ) + q)/2) (((p : ℝ) - q)/2) (x : ℝ) w =
      ((p : ℂ) * pngLog a (-w) - (q : ℂ) * pngLog a w) +
      ((((q : ℤ) - p : ℤ) : ℂ) * pngLog a 0 + ((-x : ℤ) : ℂ) * w) := by
    unfold pngPhase pngOddPhase pngEvenPhase
    push_cast
    ring
  rw [hP, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul,
    Complex.exp_nat_mul, Complex.exp_int_mul, Complex.exp_int_mul,
    exp_pngLog_eq ha hm, exp_pngLog_eq ha hp, exp_pngLog_eq ha hz,
    Complex.exp_zero, mul_one, Complex.exp_neg]
  unfold pngCircularWave
  rw [div_eq_mul_inv (a : ℂ) (Complex.exp w)]
  ring

end

end SixVertexJams.GeometricLPP
