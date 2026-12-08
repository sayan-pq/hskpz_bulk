import AggarwalHuang.DysonCriticalPhaseValueContinuity

/-! # Phase separation between steep points for different observations -/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem norm_finiteDysonPhase_observation_sub_le {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) (z : ℂ) :
    ‖finiteDysonPhase t a x z-finiteDysonPhase t b x z‖ ≤
      |a-b|/t*(‖z‖+(|a|+|b|)/2) := by
  rw [finiteDysonPhase_observation_sub x ht a b z,norm_mul,norm_div,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos ht,abs_sub_comm b a]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact add_le_add_right (div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)) _

theorem mixed_phase_norm_gap_of_error_bound {n : ℕ} (x : Fin n → ℝ)
    (t a b σ q r : ℝ) (hσ : |σ|=1) (hqr : 0 ≤ q+r) {ca cb w z : ℂ}
    (hW : finiteDysonPhase t a x w=ca+((σ*q:ℝ):ℂ))
    (hZ : finiteDysonPhase t b x z=cb-((σ*r:ℝ):ℂ))
    (hError : ‖ca-cb‖+‖finiteDysonPhase t a x z-finiteDysonPhase t b x z‖ ≤ (q+r)/2) :
    (q+r)/2 ≤ ‖finiteDysonPhase t a x w-finiteDysonPhase t a x z‖ := by
  have hId : ((σ*(q+r):ℝ):ℂ) =
      (finiteDysonPhase t a x w-finiteDysonPhase t a x z)-(ca-cb)+
        (finiteDysonPhase t a x z-finiteDysonPhase t b x z) := by
    rw [hW,hZ]
    push_cast
    ring
  have hNorm := (norm_add_le
    ((finiteDysonPhase t a x w-finiteDysonPhase t a x z)-(ca-cb))
    (finiteDysonPhase t a x z-finiteDysonPhase t b x z)).trans
      (add_le_add_left (norm_sub_le
        (finiteDysonPhase t a x w-finiteDysonPhase t a x z) (ca-cb)) _)
  rw [← hId,Complex.norm_real,Real.norm_eq_abs,abs_mul,hσ,one_mul,abs_of_nonneg hqr] at hNorm
  linarith only [hNorm,hError]

theorem dyson_mixed_observation_phase_error_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t P a b B s : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : criticalCount m ≤ P)
    (hInv : t⁻¹ ≤ P) (hShift : |a-b| ≤ 1) (hA : |a| ≤ B) (hB : |b| ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ B+s) :
    ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖+
      ‖finiteDysonPhase t a x z-finiteDysonPhase t b x z‖ ≤ |a-b| * P*(3+2*B+s) := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hNorm : 0 ≤ ‖z‖+(|a|+|b|)/2 := by positivity
  have hPhase := norm_finiteDysonPhase_observation_sub_le x ht a b z
  have hRatio : |a-b|/t ≤ |a-b| * P := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hInv (abs_nonneg (a-b))
  have hRadius : ‖z‖+(|a|+|b|)/2 ≤ 2*B+s := by linarith only [hz,hA,hB]
  have hPhase' := hPhase.trans (mul_le_mul hRatio hRadius hNorm
    (mul_nonneg (abs_nonneg (a-b)) hP0))
  have hCritical := norm_dysonCriticalPhase_sub_le_commonCap x ht hP hN hInv hShift
  nlinarith only [hPhase',hCritical]

theorem dyson_mixed_steep_phase_gap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t P a b B q r ε σ : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : criticalCount m ≤ P)
    (hInv : t⁻¹ ≤ P) (hShift : |a-b| ≤ 1) (hB : 1 ≤ B) (hA : |a| ≤ B) (hBobs : |b| ≤ B)
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hCut : ε ≤ q+r)
    (hSmall : |a-b| * P*(3+2*B) ≤ ε/4) (hσ : |σ|=1)
    {w z : ℂ} (hz : ‖z‖ ≤ B+(q+r))
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+((σ*q:ℝ):ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-((σ*r:ℝ):ℂ)) :
    (q+r)/2 ≤ ‖finiteDysonPhase t a x w-finiteDysonPhase t a x z‖ := by
  have hδ : 0 ≤ |a-b| * P := mul_nonneg (abs_nonneg (a-b)) (zero_le_one.trans hP)
  have hδBound : |a-b| * P ≤ 1/4 := by nlinarith only [hSmall,hεOne,hB,hδ]
  have hs : 0 ≤ q+r := (hε.trans_le hCut).le
  have hError := dyson_mixed_observation_phase_error_le x ht hP hN hInv hShift hA hBobs hz
  apply mixed_phase_norm_gap_of_error_bound x t a b σ q r hσ hs hW hZ
  refine hError.trans ?_
  have hLinear := mul_le_mul_of_nonneg_right hδBound hs
  nlinarith only [hSmall,hCut,hLinear]

end
end AggarwalHuang
