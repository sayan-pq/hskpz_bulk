import AggarwalHuang.DysonSaddleCondition
import AggarwalHuang.DysonBandLowHeightGradient
import AggarwalHuang.DysonShiftedPhaseSaddle
import AggarwalHuang.StieltjesBoundaryObservationArc
import AggarwalHuang.DysonPhaseCriticalPoint

/-! # Uniform conditioning of the actual saddles in a half-phase band -/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem dysonCharacteristicDerivative_eq_time_mul_hessian {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) :
    let s := stieltjesSpectralPoint u v
    1-((t*criticalCount m:ℝ):ℂ)*stieltjesInverseSquareIntegral (dysonEmpiricalLaw x : Measure ℝ) s=
      (t:ℂ)*dysonSaddleHessian x u v := by
  intro s
  have hIntegral : stieltjesInverseSquareIntegral (dysonEmpiricalLaw x : Measure ℝ) s=
      (∑ i,((s-(x i:ℂ))^2)⁻¹)/(criticalCount m:ℂ) := by
    unfold stieltjesInverseSquareIntegral
    rw [integral_dysonEmpiricalLaw_complex x (by fun_prop)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [← neg_sub s,inv_neg,neg_sq,inv_pow]
  rw [hIntegral,dysonSaddleHessian_eq_second_derivative x ht hv hMass]
  have hN : (criticalCount m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (criticalCount_pos m).ne'
  have hT : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  dsimp only [s,stieltjesSpectralPoint]
  push_cast
  field_simp [hN,hT]

theorem norm_inverse_characteristicDerivative_le_eight_count_of_height {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hHeight : Real.sqrt t/4 ≤ v) :
    let s := stieltjesSpectralPoint u v
    ‖(1-((t*criticalCount m:ℝ):ℂ)*stieltjesInverseSquareIntegral (dysonEmpiricalLaw x : Measure ℝ) s)⁻¹‖ ≤
      8*criticalCount m := by
  intro s
  let H := dysonSaddleHessian x u v
  have hCount := criticalCount_pos m
  have hRe : 0 < H.re := dysonSaddleHessian_re_pos x u hv
  have hH : 0 < ‖H‖ := hRe.trans_le (Complex.re_le_norm H)
  have hHt : 2*v^2 ≤ criticalCount m*t^2*H.re := by
    simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using
      count_time_sq_mul_re_dysonSaddleHessian_ge x ht hv hMass
  have hV : t ≤ 16*v^2 := by
    have h := (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp hHeight
    have hSq := (sq_le_sq₀ (Real.sqrt_nonneg t) (by positivity : 0 ≤ v*4)).mpr h
    rw [Real.sq_sqrt ht.le] at hSq
    nlinarith only [hSq]
  have hLower : 1 ≤ 8*criticalCount m*t*H.re := by
    apply (mul_le_mul_iff_left₀ ht).mp
    nlinarith only [hV,hHt]
  have hLowerNorm : 1 ≤ 8*criticalCount m*(t*‖H‖) := by
    have h := mul_le_mul_of_nonneg_left (Complex.re_le_norm H)
      (show 0 ≤ 8*criticalCount m*t by positivity)
    nlinarith only [hLower,h]
  rw [dysonCharacteristicDerivative_eq_time_mul_hessian x ht hv hMass,norm_inv,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact (inv_le_iff_one_le_mul₀ (mul_pos ht hH)).mpr (by nlinarith only [hLowerNorm])

theorem sqrt_time_div_four_lt_dyson_band_saddle_height {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    Real.sqrt t/4 < v := by
  by_contra! hSmall
  have h := quarter_le_height_mul_norm_deriv_phase_of_phaseBand_small_height
    x ht hv hSmall (dysonGraphEdge t x u v) k hBand
  have hD : deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (stieltjesSpectralPoint u v)=0 :=
    (deriv_finiteDysonPhase_eq_zero_iff_eq_saddle x ht hv hMass
      (by simpa only [stieltjesSpectralPoint_im] using hv)).mpr rfl
  rw [hD,norm_zero,mul_zero] at h
  norm_num at h

theorem norm_stieltjesBoundaryObservationVelocity_dyson_le_eight_count {m : ℕ}
    (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) (E : ℝ)
    (hBand : |dysonCriticalImaginaryPhase x ht E-Real.pi*((k:ℝ)+1/2)| ≤ (1/4:ℝ)) :
    ‖stieltjesBoundaryObservationVelocity (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) E‖ ≤ 8*criticalCount m := by
  let w := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (E:ℂ)
  have hPos : 0 < w.im := dysonSubordination_im_pos_of_phase_half_band x ht k E hBand
  have hData := dysonSaddle_of_subordination_im_pos x ht E hPos
  change dysonHeightMass x w.re w.im=t⁻¹ ∧ dysonGraphEdge t x w.re w.im=E at hData
  have hEta : stieltjesSpectralPoint w.re w.im=w := by simp [stieltjesSpectralPoint]
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x w.re w.im) x
      (stieltjesSpectralPoint w.re w.im)).im-Real.pi*((k:ℝ)+1/2)| ≤ (1/2:ℝ) := by
    rw [hData.2,hEta]
    change |(finiteDysonPhase t E x w).im-Real.pi*((k:ℝ)+1/2)| ≤ (1/4:ℝ) at hBand
    linarith only [hBand]
  have hHeight := sqrt_time_div_four_lt_dyson_band_saddle_height x ht hPos hData.1 k hBand'
  have h := norm_inverse_characteristicDerivative_le_eight_count_of_height x ht hPos hData.1 hHeight.le
  simpa only [stieltjesBoundaryObservationVelocity,stieltjesBoundaryObservationPath,hEta] using h

theorem norm_sub_dysonBoundarySaddles_le_eight_count_mul {m : ℕ}
    (x : Fin (m+1) → ℝ) {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) (k : ℕ)
    (hBand : ∀ E ∈ Icc a b,
      |dysonCriticalImaginaryPhase x ht E-Real.pi*((k:ℝ)+1/2)| ≤ (1/4:ℝ)) :
    let W := stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))
    ‖W b-W a‖ ≤ 8*criticalCount m*|b-a| := by
  intro W
  have hPos (E : ℝ) (hE : E ∈ Icc a b) : 0 < (W E).im :=
    dysonSubordination_im_pos_of_phase_half_band x ht k E (hBand E hE)
  have hD (E : ℝ) (hE : E ∈ Icc a b) := hasDerivAt_stieltjesBoundaryObservationPath
    (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (hPos E hE)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun E hE => (hD E hE).hasDerivWithinAt)
    (fun E hE => norm_stieltjesBoundaryObservationVelocity_dyson_le_eight_count x ht k E (hBand E hE))
    (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs] using h

theorem norm_sub_dysonBoundarySaddles_small_halfPhase_window {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P) (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4)) :
    let W := stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))
    ‖W b-W a‖ ≤ 8*criticalCount m*|b-a| := by
  intro W
  have hReference : dysonCriticalImaginaryPhase x ht (dysonGraphEdge t x u v)=
      Real.pi*((k:ℝ)+1/2) := by
    unfold dysonCriticalImaginaryPhase
    rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass]
    exact hHalf
  apply norm_sub_dysonBoundarySaddles_le_eight_count_mul x ht hab k
  intro E hE
  have hShift : |E-dysonGraphEdge t x u v| ≤ 1/(24*P^4) := by
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1,hE.1],
      by linarith only [(abs_le.mp hb).2,hE.2]⟩
  have h := dysonCriticalImaginaryPhase_small_shift x ht hP hN hInv hShift
  rwa [hReference] at h

end
end AggarwalHuang
