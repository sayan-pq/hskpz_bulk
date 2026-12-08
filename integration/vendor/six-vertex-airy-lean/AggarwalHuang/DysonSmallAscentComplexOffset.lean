import AggarwalHuang.DysonThousandthPhaseGap
import AggarwalHuang.DysonSmallPhasePointLocalization
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds
import AggarwalHuang.ExponentialCutoffShiftedLogMoment

/-! # The full complex shifted phase of a neighboring small-ascent endpoint -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_small_ascent_mixed_complex_phase_offset_error {m : ℕ}
    (x : Fin (m+1) → ℝ) {t P a b : ℝ} (ht : 0 < t) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) {z : ℂ} (hNorm : ‖z‖ ≤ 3*P)
    (hPhase : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(((P^2)⁻¹:ℝ):ℂ)) :
    ‖finiteDysonPhase t a x z-dysonCriticalPhase x ht a-(((P^2)⁻¹:ℝ):ℂ)‖ ≤ (P^2)⁻¹/4000 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hPow : P ≤ P^6 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (by norm_num : (1:ℕ) ≤ 6)
  have hB : 1 ≤ 2*P := by linarith only [hP1]
  have hBcap : 2*P ≤ 768*P^6 := by nlinarith only [hPow,hP0]
  have hBudget := polynomial_mixed_phase_smallness_thousandth hP hB hBcap hShift
  have hShiftOne : |a-b| ≤ 1 := hShift.trans ((inv_le_one₀ (by positivity : 0 < 10000*P^10)).mpr (by
    have h := one_le_pow₀ hP1 (n:=10)
    nlinarith only [h]))
  have hErr := dyson_mixed_observation_phase_error_le x ht hP1 hN hInv hShiftOne ha hb
    (by linarith only [hNorm] : ‖z‖ ≤ P+2*P)
  have hEq : finiteDysonPhase t a x z-dysonCriticalPhase x ht a-(((P^2)⁻¹:ℝ):ℂ)=
      (finiteDysonPhase t a x z-finiteDysonPhase t b x z)+
        (dysonCriticalPhase x ht b-dysonCriticalPhase x ht a) := by rw [hPhase];ring
  have hTri := norm_add_le (finiteDysonPhase t a x z-finiteDysonPhase t b x z)
    (dysonCriticalPhase x ht b-dysonCriticalPhase x ht a)
  rw [norm_sub_rev (dysonCriticalPhase x ht b) (dysonCriticalPhase x ht a)] at hTri
  have hBound : |a-b| *P*(3+2*P+2*P) ≤ (P^2)⁻¹/4000 := by
    convert hBudget using 1 <;> ring
  have hErr' : ‖finiteDysonPhase t a x z-finiteDysonPhase t b x z‖+
      ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖ ≤ (P^2)⁻¹/4000 := by
    have h := hErr.trans hBound
    simpa only [add_comm] using h
  rw [hEq]
  exact hTri.trans hErr'

end
end AggarwalHuang
