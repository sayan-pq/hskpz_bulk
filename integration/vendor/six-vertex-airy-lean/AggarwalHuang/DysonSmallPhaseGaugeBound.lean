import AggarwalHuang.DysonMixedObservationPhaseGap
import AggarwalHuang.DysonSmallPhasePointLocalization
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds
import AggarwalHuang.DysonBoundaryGlobalPhaseStrip
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform mixed-observation gauges in the genuine small phase core -/

namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section

theorem small_phase_mixed_observation_error_budget {P : ℝ} (hP : 2 ≤ P) :
    (10000*P^10)⁻¹*P*(3+4*P)+(P^2)⁻¹ ≤ 1 := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hPow : P^2 ≤ P^10 := pow_le_pow_right₀ hP1 (by norm_num)
  have hError : (10000*P^10)⁻¹*P*(3+4*P) ≤ 7/10000 := by
    calc
      _ ≤ (10000*P^10)⁻¹*P*(7*P) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hP1]
      _ = (7*P^2)/(10000*P^10) := by field_simp
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0 < 10000*P^10)).mpr
        nlinarith only [hPow]
  have hEps : (P^2)⁻¹ ≤ 1/4 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
    nlinarith only [hP,sq_nonneg (P-2)]
  linarith only [hError,hEps]

theorem dyson_small_phase_mixed_real_gap_le_one
    {m : ℕ} (x : Fin (m+1) → ℝ) {t P a b q₁ q₂ : ℝ}
    (ht : 0 < t) (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (hShift : |a-b| ≤ (10000*P^10)⁻¹)
    (hq₁ : 0 ≤ q₁) (hqP₁ : q₁ ≤ (P^2)⁻¹) (hq₂ : 0 ≤ q₂) (hqP₂ : q₂ ≤ (P^2)⁻¹)
    {z₁ z₂ : ℂ} (hNorm : ‖z₁‖ ≤ 3*P)
    (hPhase₁ : finiteDysonPhase t a x z₁=dysonCriticalPhase x ht a+(q₁:ℂ))
    (hPhase₂ : finiteDysonPhase t b x z₂=dysonCriticalPhase x ht b+(q₂:ℂ)) :
    |(finiteDysonPhase t b x z₁).re-(finiteDysonPhase t b x z₂).re| ≤ 1 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hDen : 1 ≤ 10000*P^10 := by
    have h := one_le_pow₀ hP1 (n:=10)
    nlinarith only [h]
  have hShiftOne : |a-b| ≤ 1 := hShift.trans (inv_le_one_of_one_le₀ hDen)
  have hErr := dyson_mixed_observation_phase_error_le x ht hP1 hN hInv hShiftOne ha hb
    (show ‖z₁‖ ≤ P+2*P by linarith only [hNorm])
  have hDiff : |q₁-q₂| ≤ (P^2)⁻¹ := abs_le.mpr ⟨by linarith,by linarith⟩
  have hId : finiteDysonPhase t b x z₁-finiteDysonPhase t b x z₂=
      (dysonCriticalPhase x ht a-dysonCriticalPhase x ht b)-
        (finiteDysonPhase t a x z₁-finiteDysonPhase t b x z₁)+((q₁-q₂:ℝ):ℂ) := by
    rw [hPhase₁,hPhase₂]
    push_cast
    ring
  have hTri := (norm_add_le
    ((dysonCriticalPhase x ht a-dysonCriticalPhase x ht b)-
      (finiteDysonPhase t a x z₁-finiteDysonPhase t b x z₁)) ((q₁-q₂:ℝ):ℂ)).trans
    (add_le_add_left (norm_sub_le _ _) _)
  have hRe := Complex.abs_re_le_norm (finiteDysonPhase t b x z₁-finiteDysonPhase t b x z₂)
  rw [Complex.sub_re] at hRe
  rw [hId] at hRe
  rw [Complex.norm_real,Real.norm_eq_abs] at hTri
  have hErr' : ‖dysonCriticalPhase x ht a-dysonCriticalPhase x ht b‖+
      ‖finiteDysonPhase t a x z₁-finiteDysonPhase t b x z₁‖ ≤
      (10000*P^10)⁻¹*P*(3+4*P) := by
    have hMul := mul_le_mul_of_nonneg_right hShift
      (by positivity : 0 ≤ P*(3+4*P))
    exact hErr.trans (by nlinarith only [hMul])
  have hBudget := small_phase_mixed_observation_error_budget hP
  linarith only [hRe,hTri,hDiff,hErr',hBudget]

theorem gaussianInverseHeat_ratio_norm_le_three_of_real_phase_gap
    {n : ℕ} (x : Fin n → ℝ) (t b : ℝ) {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (hGap : |(finiteDysonPhase t b x z₁).re-(finiteDysonPhase t b x z₂).re| ≤ 1) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂‖ ≤ 3 ∧
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ 3 := by
  have hExp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  constructor
  · rw [norm_div,norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hz₁,
      norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hz₂,←Real.exp_sub]
    exact (Real.exp_le_exp.mpr (abs_le.mp hGap).2).trans hExp
  · rw [norm_div,norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hz₂,
      norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t b hz₁,←Real.exp_sub]
    exact (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hGap).1])).trans hExp

theorem dyson_small_phase_mixed_gauge_bound
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b P q₁ q₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (hShift : |a-b| ≤ (10000*P^10)⁻¹)
    (hq₁ : 0 ≤ q₁) (hqP₁ : q₁ ≤ (P^2)⁻¹) (hq₂ : 0 ≤ q₂) (hqP₂ : q₂ ≤ (P^2)⁻¹)
    {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (hPhase₁ : finiteDysonPhase t a x z₁=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q₁:ℂ))
    (hPhase₂ : finiteDysonPhase t b x z₂=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q₂:ℂ)) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂‖ ≤ 3 ∧
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ 3 := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hB : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4 := by rw [hGraph₁];exact hBand₁
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le (σ:=1) x ht hv₁ hMass₁ k₁ hB
    hP (Or.inl rfl) hq₁ hqP₁ hz₁ (by rw [hGraph₁];simpa only [Complex.ofReal_one,mul_one] using hPhase₁)
  have hBall : z₁ ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm];linarith only [hSmall,hv₁])
  have hNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ hGraph₁
    k₁ (hBand₁.trans (by norm_num)) hP1 hN hT hInv ha hBall).1
  have hCa : dysonCriticalPhase x ht a=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁) := by
    unfold dysonCriticalPhase
    rw [←hGraph₁,stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁]
  have hCb : dysonCriticalPhase x ht b=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂) := by
    unfold dysonCriticalPhase
    rw [←hGraph₂,stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂]
  exact gaussianInverseHeat_ratio_norm_le_three_of_real_phase_gap x t b hz₁ hz₂
    (dyson_small_phase_mixed_real_gap_le_one x ht (by linarith only [hP]) hN hInv ha hb hShift
      hq₁ hqP₁ hq₂ hqP₂ hNorm (by rw [hCa];exact hPhase₁) (by rw [hCb];exact hPhase₂))

end
end AggarwalHuang
