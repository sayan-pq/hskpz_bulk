import AggarwalHuang.DysonPolynomialThresholdWindow

/-! # A smaller polynomial observation window for mixed phase estimates -/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem narrow_polynomial_window_le {P : ℝ} (hP : 1 ≤ P) :
    (20000*P^10)⁻¹ ≤ (24*P^4)⁻¹ := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPower : P^4 ≤ P^10 := by
    calc
      _ ≤ P^4*P^6 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP)
      _ = _ := by ring
  apply inv_anti₀ (by positivity : 0 < 24*P^4)
  nlinarith only [hPower,pow_nonneg hP0.le 10]

theorem narrow_polynomial_window_total_shift {P s : ℝ} (hP : 1 ≤ P) :
    let η := (20000*P^10)⁻¹
    |(s+η)-(s-η)|=(10000*P^10)⁻¹ := by
  intro η
  have hη : 0 ≤ η := by dsimp only [η];positivity
  rw [show (s+η)-(s-η)=2*η by ring,abs_of_nonneg (mul_nonneg (by norm_num) hη)]
  dsimp only [η]
  field_simp
  norm_num

theorem dysonCountVariance_le_narrow_polynomial_separated_covariance {n : ℕ}
    (hn : 0 < n) {t P : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : (n:ℝ) ≤ P)
    (hInv : t⁻¹ ≤ P) (x : closedChamber n) (s : ℝ) :
    let η := (20000*P^10)⁻¹
    variance (fun y => (gueCountAbove s y:ℝ)) (dysonMotionMeasure t x) ≤
      2*|covariance (fun y => (gueCountAbove (s+η) y:ℝ))
        (fun y => (gueCountAbove (s-η) y:ℝ)) (dysonMotionMeasure t x)|+1 := by
  intro η
  have hη : 0 ≤ η := by dsimp only [η];positivity
  apply dysonCountVariance_le_separated_covariance_add_one hn ht x
    (sub_le_self _ hη) (le_add_of_nonneg_right hη)
  have hSmall : 2*η ≤ 2*(24*P^4)⁻¹ :=
    mul_le_mul_of_nonneg_left (narrow_polynomial_window_le hP) (by norm_num)
  have hWidth := hSmall.trans (polynomial_threshold_window_width hn hP hN ht hInv)
  convert hWidth using 1
  ring

end
end AggarwalHuang
