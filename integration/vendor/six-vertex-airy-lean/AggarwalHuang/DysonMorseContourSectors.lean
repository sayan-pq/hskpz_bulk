import AggarwalHuang.DysonMorseSteepSegments
import AggarwalHuang.DysonGeneralHeightContour
import AggarwalHuang.DysonGlobalVerticalDescent

/-!
# The original global contours occupy opposite sectors of the exact Morse chart
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def dysonRotatedMorseCoordinate {n : ℕ} (x : Fin n → ℝ)
    (t u v : ℝ) (c w : ℂ) : ℂ := dysonSaddleMorseCoordinate x t u v w/c

theorem re_phase_eq_rotatedMorse_quadratic {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {w : ℂ} (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100)) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    let R := dysonRotatedMorseCoordinate x t u v c w
    (finiteDysonPhase t y x w).re-(finiteDysonPhase t y x s).re =
      ‖dysonSaddleHessian x u v‖/2*(R.re^2-R.im^2) := by
  intro s y R
  obtain ⟨hDiff,hZero,hId,hBound⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  have hcNZ : c ≠ 0 := by intro he; rw [he,norm_zero] at hc; norm_num at hc
  have he : dysonSaddleHessian x u v*(dysonSaddleMorseCoordinate x t u v w)^2 =
      (‖dysonSaddleHessian x u v‖:ℂ)*R^2 := by
    rw [← hAsc]
    dsimp only [R,dysonRotatedMorseCoordinate]
    field_simp
  have hP := hId w hw
  rw [show dysonSaddleHessian x u v*(dysonSaddleMorseCoordinate x t u v w)^2/2 =
    (((‖dysonSaddleHessian x u v‖/2:ℝ):ℂ)*R^2) by rw [he]; push_cast; ring] at hP
  have hRe := congrArg Complex.re hP
  simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    pow_two,mul_zero,zero_mul,sub_zero] using hRe

/-- Every point of the actual characteristic contour lies in the ascent sector
of the same local Morse chart. -/
theorem dysonBoundary_in_morse_ascent_sector {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    (q : ℝ)
    (hw : stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (q:ℂ) ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100)) :
    let w := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (q:ℂ)
    let R := dysonRotatedMorseCoordinate x t u v c w
    |R.im| ≤ |R.re| := by
  intro w R
  have hA := re_finiteDysonPhase_boundary_subordination_min_at x ht (dysonGraphEdge t x u v) q
  dsimp only at hA
  rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass] at hA
  have hRe := re_phase_eq_rotatedMorse_quadratic x ht hv hMass c hc hAsc hw
  change _ = ‖dysonSaddleHessian x u v‖/2*(R.re^2-R.im^2) at hRe
  have hHp : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hNonneg : 0 ≤ ‖dysonSaddleHessian x u v‖/2*(R.re^2-R.im^2) := by
    rw [← hRe]
    simpa only [stieltjesSpectralPoint,mul_comm] using sub_nonneg.mpr hA
  have hSq : R.im^2 ≤ R.re^2 := by
    have h := (mul_nonneg_iff_of_pos_left (half_pos hHp)).mp hNonneg
    linarith only [h]
  exact (sq_le_sq₀ (abs_nonneg R.im) (abs_nonneg R.re)).mp (by simpa only [sq_abs] using hSq)

/-- The original vertical contour, away from the saddle itself, lies strictly
inside the opposite (descent) sector. -/
theorem dysonVertical_in_morse_descent_sector {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {q : ℝ} (hq : 0 < q) (hne : q ≠ v)
    (hw : (u:ℂ)+(q:ℂ)*I ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100)) :
    let R := dysonRotatedMorseCoordinate x t u v c ((u:ℂ)+(q:ℂ)*I)
    |R.re| < |R.im| := by
  intro R
  have hD := re_finiteDysonPhase_vertical_gaussian_le x (E := dysonGraphEdge t x u v) ht hv hMass hq
  have hStrict : -(v^2*dysonHeightMassSq x u v/64)*(q-v)^2 < 0 := by
    have hJ := dysonHeightMassSq_pos x u hv
    have hQ := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hQ
  have hRe := re_phase_eq_rotatedMorse_quadratic x ht hv hMass c hc hAsc hw
  have hHp : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hNeg : ‖dysonSaddleHessian x u v‖/2*(R.re^2-R.im^2) < 0 := by
    rw [← hRe]
    simpa only [mul_comm] using hD.trans_lt hStrict
  have hSq : R.re^2 < R.im^2 := by
    have h : R.re^2-R.im^2 < 0 := (mul_lt_mul_iff_left₀ (half_pos hHp)).mp
      (by simpa only [zero_mul,mul_comm] using hNeg)
    linarith only [h]
  exact (sq_lt_sq₀ (abs_nonneg R.re) (abs_nonneg R.im)).mp (by simpa only [sq_abs] using hSq)

end
end AggarwalHuang
