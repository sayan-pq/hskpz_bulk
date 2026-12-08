import AggarwalHuang.DysonThousandthPhaseGap
import AggarwalHuang.DysonSmallPhasePointLocalization
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds
import AggarwalHuang.ExponentialCutoffShiftedLogMoment

/-! # The actual shifted phase of a neighboring small-ascent endpoint -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_small_ascent_mixed_phase_offset_error {m : ℕ}
    (x : Fin (m+1) → ℝ) {t P a b : ℝ} (ht : 0 < t) (hP : 1000000 ≤ P)
    (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) {z : ℂ} (hNorm : ‖z‖ ≤ 3*P)
    (hPhase : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(((P^2)⁻¹:ℝ):ℂ)) :
    |(finiteDysonPhase t a x z-dysonCriticalPhase x ht a).re-(P^2)⁻¹| ≤ (P^2)⁻¹/4000 := by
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
  have hAbs := Complex.abs_re_le_norm
    (finiteDysonPhase t a x z-dysonCriticalPhase x ht a-(((P^2)⁻¹:ℝ):ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at hAbs
  rw [hEq] at hAbs
  have hBound : |a-b| *P*(3+2*P+2*P) ≤ (P^2)⁻¹/4000 := by
    convert hBudget using 1 <;> ring
  have hErr' : ‖finiteDysonPhase t a x z-finiteDysonPhase t b x z‖+
      ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖ ≤ (P^2)⁻¹/4000 := by
    have h := hErr.trans hBound
    simpa only [add_comm] using h
  exact hAbs.trans (hTri.trans hErr')

theorem dyson_small_ascent_mixed_phase_offset_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P a : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P)
    (hT : t ≤ P) (hInv : t⁻¹ ≤ P) (ha : |a| ≤ P) (hb : |dysonGraphEdge t x u v| ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹)
    {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(((P^2)⁻¹:ℝ):ℂ)) :
    let R := (finiteDysonPhase t a x z-dysonCriticalPhase x ht a).re
    |R-(P^2)⁻¹| ≤ (P^2)⁻¹/4000 ∧ (P^2)⁻¹/2 ≤ R ∧ R ≤ 2*(P^2)⁻¹ ∧ 0 < R ∧ R ≤ 1 := by
  intro R
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le x ht hv hMass k hBand hP
    (σ:=1) (Or.inl rfl) (inv_nonneg.mpr (sq_nonneg P)) le_rfl hz
    (by simpa only [Complex.ofReal_one,mul_one] using hPhase)
  have hBall : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := Metric.mem_ball.mpr (by
    rw [dist_eq_norm];linarith only [hSmall,hv])
  have hNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv hMass rfl k
    (hBand.trans (by norm_num)) hP1 hN hT hInv hb hBall).1
  have hCritical := dysonCriticalPhase_eq_mass_saddle x ht hv hMass rfl
  have hPhase' : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u v)+(((P^2)⁻¹:ℝ):ℂ) := by rw [hCritical];exact hPhase
  have hErr := dyson_small_ascent_mixed_phase_offset_error x ht hP hN hInv ha hb hShift hNorm hPhase'
  change |R-(P^2)⁻¹| ≤ (P^2)⁻¹/4000 at hErr
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hεBound : (P^2)⁻¹ ≤ 1/4 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
    nlinarith only [hP,sq_nonneg (P-1000000)]
  exact ⟨hErr,by linarith only [(abs_le.mp hErr).1,hε],by linarith only [(abs_le.mp hErr).2,hε],
    by linarith only [(abs_le.mp hErr).1,hε],by linarith only [(abs_le.mp hErr).2,hε,hεBound]⟩

end
end AggarwalHuang
