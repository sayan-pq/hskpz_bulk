import AggarwalHuang.DysonSmallPhasePolynomialPosition
import AggarwalHuang.DysonNearFarLogarithmicBudget
import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel

/-! # Source-only slope and small-phase data for the damped middle rectangle -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1600000

theorem abs_log_observation_slope_le_commonCap {t a b P : ℝ}
    (ht : 0 < t) (hP : 2 ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : b < a) (hShift : |a-b|=(10000*P^10)⁻¹) :
    |Real.log ((a-b)/t)| ≤ 25*Real.log P := by
  have hP0 : 0 < P := by linarith only [hP]
  have hDiff : a-b=(10000*P^10)⁻¹ := by
    simpa only [abs_of_pos (sub_pos.mpr hab)] using hShift
  have hLogP : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hLogT : |Real.log t| ≤ Real.log P := by
    have hUpper := Real.log_le_log ht hT
    have hLower := Real.log_le_log (inv_pos.mpr ht) hInv
    rw [Real.log_inv] at hLower
    exact abs_le.mpr ⟨by linarith only [hLower],hUpper⟩
  have hLogC : Real.log 10000 ≤ 14*Real.log P := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 10000) (by norm_num : (10000:ℝ) ≤ 2^14)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hP
    linarith only [h,h2]
  have hEq : Real.log ((a-b)/t)= -Real.log 10000-10*Real.log P-Real.log t := by
    rw [hDiff,Real.log_div (inv_ne_zero (by positivity : (10000:ℝ)*P^10 ≠ 0)) ht.ne',
      Real.log_inv,Real.log_mul (by norm_num : (10000:ℝ) ≠ 0) (pow_ne_zero 10 hP0.ne'),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  rw [hEq]
  have hFirst : |-Real.log 10000-10*Real.log P|=Real.log 10000+10*Real.log P := by
    rw [abs_of_nonpos (by nlinarith only [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10000),hLogP])]
    ring
  have h := abs_sub (-Real.log 10000-10*Real.log P) (Real.log t)
  rw [hFirst] at h
  linarith only [h,hLogC,hLogT]

theorem norm_observation_slope_signed_sub_le_one {t a b P : ℝ}
    (ht : 0 < t) (hP : 1 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) {w z : ℂ}
    (hw : ‖w‖ ≤ 3*P) (hz : ‖z‖ ≤ 3*P) (e j : Bool) :
    ‖((((a-b)/t:ℝ):ℂ))*(dysonConjugateIf e w-dysonConjugateIf j z)‖ ≤ 1 := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hDelta : |(a-b)/t| ≤ (10000*P^10)⁻¹*P := by
    rw [abs_div,abs_of_pos ht,div_eq_mul_inv]
    exact mul_le_mul hShift hInv (inv_nonneg.mpr ht.le) (by positivity)
  have hDist : ‖dysonConjugateIf e w-dysonConjugateIf j z‖ ≤ 6*P :=
    (norm_sub_le _ _).trans (by rw [norm_dysonConjugateIf,norm_dysonConjugateIf];linarith only [hw,hz])
  have hPower : P^2 ≤ P^10 := by
    have hh := le_mul_of_one_le_right (sq_nonneg P) (one_le_pow₀ hP : 1 ≤ P^8)
    convert hh using 1
    ring
  have hBudget : 6*P^2 ≤ 10000*P^10 := by nlinarith only [hPower,pow_nonneg hP0.le 10]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ ((10000*P^10)⁻¹*P)*(6*P) := mul_le_mul hDelta hDist (norm_nonneg _) (by positivity)
    _ = (10000*P^10)⁻¹*(6*P^2) := by ring
    _ ≤ (10000*P^10)⁻¹*(10000*P^10) := mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem norm_dyson_band_phase_point_le_three_commonCap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P q σ : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hE : |dysonGraphEdge t x u v| ≤ P) (hσ : σ=1 ∨ σ= -1)
    (hq : 0 ≤ q) (hSmall : q ≤ 100*(P^2)⁻¹) {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q:ℝ):ℂ)) :
    ‖z‖ ≤ 3*P := by
  exact (dyson_band_small_phase_point_commonCap_bounds x ht hv hMass rfl k
    (hBand.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) hP hN hT hInv hE hσ hq hSmall hz (by simpa only [Complex.ofReal_mul,mul_comm] using hPhase)).1

end
end AggarwalHuang
