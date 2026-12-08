import AggarwalHuang.DysonNearbySaddlePolynomial
import AggarwalHuang.DysonBandMorseScale

/-! # Polynomial source bounds place the complete local core inside both charts -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem tiny_shift_saddle_distance_le_height_div_12800 {t P v δ : ℝ}
    (ht : 0 < t) (hP : 2 ≤ P) (hInv : t⁻¹ ≤ P) (hHeight : Real.sqrt t/4 ≤ v)
    (hShift : δ ≤ (10000*P^10)⁻¹) : 8*P*δ ≤ v/12800 := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hPow8 : (256:ℝ) ≤ P^8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 8
    norm_num at h
    exact h
  have hPow9 : 256*P ≤ P^9 := by nlinarith only [mul_le_mul_of_nonneg_right hPow8 hP0.le]
  have hRoot := inv_commonCap_le_sqrt_time ht hP1 hInv
  calc
    _ ≤ 8*P*(10000*P^10)⁻¹ := mul_le_mul_of_nonneg_left hShift (by positivity)
    _ = 1/(1250*P^9) := by field_simp;norm_num
    _ ≤ 1/(51200*P) := one_div_le_one_div_of_le (by positivity) (by nlinarith only [hPow9,hP0])
    _ = (P⁻¹/4)/12800 := by field_simp;norm_num
    _ ≤ (Real.sqrt t/4)/12800 := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hRoot (by norm_num)) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right hHeight (by norm_num)

theorem half_height_le_of_close_spectral_points {u₁ v₁ u₂ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hClose : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ v₁/12800) :
    v₁/2 ≤ v₂ := by
  have h := (Complex.abs_im_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)).trans hClose
  simp only [Complex.sub_im,stieltjesSpectralPoint_im] at h
  linarith only [(abs_le.mp h).1,hv₁]

theorem morse_core_phase_budget {P v κ : ℝ} (hP : 1000000 ≤ P)
    (hMorse : 1 ≤ 5*v^2*κ) :
    100*(P^2)⁻¹ ≤ κ*(v/12800)^2/2 := by
  have hP0 : 0 < P := by linarith only [hP]
  have hBudget : (100:ℝ)/(P^2) ≤ 1/(10*12800^2) := by
    apply (div_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP,sq_nonneg (P-1000000)]
  have hLower : (1:ℝ)/(10*12800^2) ≤ κ*(v/12800)^2/2 := by
    nlinarith only [hMorse]
  simpa only [div_eq_mul_inv] using hBudget.trans hLower

theorem dysonSaddle_height_le_commonCap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hP : 0 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) : v ≤ P := by
  have hV := dysonSaddle_height_sq_le_count_mul_time x ht hv hMass
  have hV' : v^2 ≤ criticalCount m*t := by
    simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hV
  have hProd := mul_le_mul hN hT ht.le hP
  nlinarith only [hV',hProd,hv,hP]

end
end AggarwalHuang
