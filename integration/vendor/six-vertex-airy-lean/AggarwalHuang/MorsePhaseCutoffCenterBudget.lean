import AggarwalHuang.DysonMorseSmallPhaseScale

/-!
# A polynomial observation window fits inside the local phase radius
-/

namespace AggarwalHuang

noncomputable section

theorem inverse_square_le_morse_phase_radius {P κ r : ℝ}
    (hP : 1 ≤ P) (hr : 0 ≤ r) (hκ : κ ≤ 2*P)
    (hScale : κ*r^2/2=(P^2)⁻¹) : (P^2)⁻¹ ≤ r := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hCoefficient : P*(P^2)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv]
    apply (div_le_one (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP]
  have hScaled := mul_le_mul_of_nonneg_right hκ (sq_nonneg r)
  have hRadius : (P^2)⁻¹ ≤ P*r^2 := by nlinarith only [hScaled,hScale]
  have hFirst := mul_le_mul_of_nonneg_right hRadius hε.le
  have hSecond := mul_le_mul_of_nonneg_right hCoefficient (sq_nonneg r)
  have hSq : ((P^2)⁻¹)^2 ≤ r^2 := by nlinarith only [hFirst,hSecond]
  nlinarith only [hSq,hr,hε]

theorem eight_count_polynomial_window_le_inverse_square {P : ℝ} (hP : 1 ≤ P) :
    8*P*(10000*P^10)⁻¹ ≤ (P^2)⁻¹ := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPow : P^3 ≤ P^10 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP : (1:ℝ)≤P^7) (pow_nonneg hP0.le 3)
    convert h using 1 <;> ring
  have hBound : 8*P*P^2 ≤ 1*(10000*P^10) := by
    nlinarith only [hPow,pow_nonneg hP0.le 10]
  have hTyped : (8*P)/(10000*P^10) ≤ (1:ℝ)/(P^2) :=
    (div_le_div_iff₀ (by positivity : 0 < 10000*P^10) (sq_pos_of_pos hP0)).mpr hBound
  simpa only [div_eq_mul_inv,one_mul] using hTyped

theorem norm_centers_le_morse_phase_radius_of_polynomial_window
    {s₁ s₂ : ℂ} {P N κ r a b : ℝ}
    (hP : 1 ≤ P) (hNP : N ≤ P) (hr : 0 ≤ r) (hκ : κ ≤ 2*P)
    (hScale : κ*r^2/2=(P^2)⁻¹)
    (hWindow : |a-b| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖s₂-s₁‖ ≤ 8*N*|a-b|) : ‖s₂-s₁‖ ≤ r := by
  have hScaled := mul_le_mul hNP hWindow (abs_nonneg (a-b)) (zero_le_one.trans hP)
  have hBound : 8*N*|a-b| ≤ 8*P*(10000*P^10)⁻¹ := by nlinarith only [hScaled]
  exact hCenters.trans (hBound.trans ((eight_count_polynomial_window_le_inverse_square hP).trans
    (inverse_square_le_morse_phase_radius hP hr hκ hScale)))

end
end AggarwalHuang
