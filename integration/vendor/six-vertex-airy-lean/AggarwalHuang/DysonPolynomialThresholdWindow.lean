import AggarwalHuang.DysonSeparatedVarianceReduction

/-! # An explicit inverse-polynomial threshold separation -/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

theorem polynomial_threshold_window_width {n : ℕ} {P t : ℝ}
    (hnPos : 0 < n) (hP : 1 ≤ P) (hN : (n:ℝ) ≤ P) (ht : 0 < t) (hInv : t⁻¹ ≤ P) :
    2*(24*P^4)⁻¹ ≤ Real.sqrt t/(6*(n:ℝ)^2*Real.sqrt (n:ℝ)) := by
  have hNR : (0:ℝ) < n := by exact_mod_cast hnPos
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hIt : P⁻¹ ≤ t := (inv_le_inv₀ ht (inv_pos.mpr hP0)).mp (by simpa only [inv_inv] using hInv)
  have hIP : P⁻¹ ≤ 1 := (inv_le_one₀ hP0).mpr hP
  have hSq : P⁻¹^2 ≤ P⁻¹ := by nlinarith [inv_nonneg.mpr hP0.le]
  have hS : P⁻¹ ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (hSq.trans hIt)
  have hSN : Real.sqrt (n:ℝ) ≤ P := Real.sqrt_le_iff.mpr ⟨hP0.le,by nlinarith only [hN,hP]⟩
  have hN2 : (n:ℝ)^2 ≤ P^2 := by gcongr
  have hC : 6*(n:ℝ)^2*Real.sqrt (n:ℝ) ≤ 6*P^3 := by
    calc
      _ ≤ 6*P^2*P := mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num)) hSN
        (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hWidth : (2*(24*P^4)⁻¹)*(6*(n:ℝ)^2*Real.sqrt (n:ℝ)) ≤ Real.sqrt t := by
    calc
      _ ≤ (2*(24*P^4)⁻¹)*(6*P^3) := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = P⁻¹/2 := by field_simp; ring
      _ ≤ P⁻¹ := by nlinarith [inv_nonneg.mpr hP0.le]
      _ ≤ _ := hS
  exact (le_div_iff₀ (by positivity)).mpr hWidth

theorem dysonCountVariance_le_polynomial_separated_covariance {n : ℕ}
    (hn : 0 < n) {t P : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : (n:ℝ) ≤ P)
    (hInv : t⁻¹ ≤ P) (x : closedChamber n) (s : ℝ) :
    let η := (24*P^4)⁻¹
    variance (fun y => (gueCountAbove s y:ℝ)) (dysonMotionMeasure t x) ≤
      2*|covariance (fun y => (gueCountAbove (s+η) y:ℝ))
        (fun y => (gueCountAbove (s-η) y:ℝ)) (dysonMotionMeasure t x)|+1 := by
  intro η
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  apply dysonCountVariance_le_separated_covariance_add_one hn ht x
    (sub_le_self _ hη) (le_add_of_nonneg_right hη)
  have hWidth := polynomial_threshold_window_width hn hP hN ht hInv
  convert hWidth using 1
  dsimp only [η]
  ring

end
end AggarwalHuang
