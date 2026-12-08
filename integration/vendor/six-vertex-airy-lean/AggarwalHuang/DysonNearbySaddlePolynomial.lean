import AggarwalHuang.DysonNearbySaddleHessian

/-! # An inverse-polynomial observation window fixes the local steep angles -/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem inv_commonCap_le_sqrt_time {t P : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hInv : t⁻¹ ≤ P) :
    P⁻¹ ≤ Real.sqrt t := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hIt : P⁻¹ ≤ t := (inv_le_inv₀ ht (inv_pos.mpr hP0)).mp (by simpa only [inv_inv] using hInv)
  have hIP : P⁻¹ ≤ 1 := (inv_le_one₀ hP0).mpr hP
  have hSq : P⁻¹^2 ≤ P⁻¹ := by nlinarith [inv_nonneg.mpr hP0.le]
  exact Real.le_sqrt_of_sq_le (hSq.trans hIt)

theorem tiny_shift_saddle_distance_le_height_fraction {t P v δ : ℝ}
    (ht : 0 < t) (hP : 1 ≤ P) (hInv : t⁻¹ ≤ P) (hHeight : Real.sqrt t/4 ≤ v)
    (hShift : δ ≤ (10000*P^10)⁻¹) : 8*P*δ ≤ v/72 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPow : P ≤ P^9 := by
    have h := le_mul_of_one_le_right hP0.le (one_le_pow₀ hP : 1 ≤ P^8)
    convert h using 1
    ring
  have hRoot := inv_commonCap_le_sqrt_time ht hP hInv
  calc
    _ ≤ 8*P*(10000*P^10)⁻¹ := mul_le_mul_of_nonneg_left hShift (by positivity)
    _ = 1/(1250*P^9) := by field_simp;norm_num
    _ ≤ 1/(288*P) := one_div_le_one_div_of_le (by positivity) (by nlinarith only [hPow,hP0])
    _ = (P⁻¹/4)/72 := by field_simp;norm_num
    _ ≤ (Real.sqrt t/4)/72 := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hRoot (by norm_num)) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right hHeight (by norm_num)

theorem norm_dysonSaddleHessian_sub_small_halfPhase_window {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P) (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a| ≤ (10000*P^10)⁻¹) :
    ‖dysonSaddleHessian x u₂ v₂-dysonSaddleHessian x u₁ v₁‖ ≤
      ‖dysonSaddleHessian x u₁ v₁‖/8 := by
  have hReference : dysonCriticalImaginaryPhase x ht (dysonGraphEdge t x u v)=
      Real.pi*((k:ℝ)+1/2) := by
    unfold dysonCriticalImaginaryPhase
    rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass]
    exact hHalf
  have hBand₁ := dysonCriticalImaginaryPhase_small_shift x ht hP hN hInv ha
  rw [hReference] at hBand₁
  unfold dysonCriticalImaginaryPhase at hBand₁
  rw [← hGraph₁,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁] at hBand₁
  have hHeight : Real.sqrt t/4 ≤ v₁ :=
    (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k
      (hBand₁.trans (by norm_num))).le
  have hPoint := norm_sub_dysonBoundarySaddles_small_halfPhase_window x ht hv hMass k hHalf
    hP hN hInv hab ha hb
  dsimp only [stieltjesBoundaryObservationPath] at hPoint
  rw [← hGraph₁,← hGraph₂,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁,
    stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂] at hPoint
  rw [hGraph₁,hGraph₂] at hPoint
  have hPoint' : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 8*P*|b-a| :=
    hPoint.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 8)) (abs_nonneg _))
  have hClose := hPoint'.trans (tiny_shift_saddle_distance_le_height_fraction ht hP hInv hHeight hShift)
  exact norm_nearby_dysonSaddleHessian_sub_le_one_eighth x ht hv₁ hv₂ hMass₁ hMass₂ hClose

end
end AggarwalHuang
