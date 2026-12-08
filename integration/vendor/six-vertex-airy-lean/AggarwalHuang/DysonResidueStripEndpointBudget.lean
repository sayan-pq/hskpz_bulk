import AggarwalHuang.SmallShiftFirstPrimitiveBudget
import AggarwalHuang.DysonResidueCutoffBudgets
import AggarwalHuang.DysonSmallPhasePointLocalization
import AggarwalHuang.DysonSeparatedAscentPhaseGap
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds

/-! # Source bounds for the first-primitive mixed-strip endpoints -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section

theorem small_observation_window_scaled_shift_budget {P t a b : ℝ}
    (hP : 2 ≤ P) (ht : 0 < t) (hInv : t⁻¹ ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) : 6*(|a-b|/t)*P ≤ 1 := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hPow : P^2 ≤ P^10 := pow_le_pow_right₀ hP1 (by norm_num)
  have hMul := mul_le_mul hShift hInv (inv_pos.mpr ht).le
    (by positivity : 0 ≤ (10000*P^10)⁻¹)
  have hScaled := mul_le_mul_of_nonneg_right hMul hP0.le
  have hBudget : 6*((10000*P^10)⁻¹*P)*P ≤ 1 := by
    have hEq : 6*((10000*P^10)⁻¹*P)*P=(6*P^2)/(10000*P^10) := by field_simp
    rw [hEq]
    apply (div_le_one (by positivity : 0 < 10000*P^10)).mpr
    nlinarith only [hPow,pow_nonneg hP0.le 10]
  rw [div_eq_mul_inv]
  nlinarith only [hScaled,hBudget]

theorem norm_dyson_small_ascent_point_le_three_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v E P q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hGraph : dysonGraphEdge t x u v=E) (k : ℕ)
    (hBand : |(finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hE : |E| ≤ P) (hq : 0 ≤ q) (hCore : q ≤ (P^2)⁻¹) {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t E x z=finiteDysonPhase t E x (stieltjesSpectralPoint u v)+(q:ℂ)) :
    ‖z‖ ≤ 3*P := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hB : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by rw [hGraph];exact hBand
  have hSmall := dyson_small_phase_point_norm_sub_saddle_le (σ:=1) x ht hv hMass k hB hP
    (Or.inl rfl) hq hCore hz (by rw [hGraph];simpa only [Complex.ofReal_one,mul_one] using hPhase)
  have hBall : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm];linarith only [hSmall,hv])
  exact (dyson_band_morse_source_point_commonCap_bounds x ht hv hMass hGraph k
    (hBand.trans (by norm_num)) hP1 hN hT hInv hE hBall).1

theorem dyson_small_ascent_first_primitive_endpoint_budget {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P q : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hNe : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (hq : 0 ≤ q) (hCore : q ≤ (P^2)⁻¹) {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q:ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ))
    (hGap : dysonResidueRadialCutoff x u₂ v₂ P/10 ≤ |z.re-w.re|) :
    let R := dysonResidueRadialCutoff x u₁ v₁ P
    let δ := |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|/t
    R*‖scaledExponentialDoublePolePrimitiveDeriv δ (z-w)‖ ≤ 200*Real.log P ∧
      R*‖(z-w)⁻¹‖ ≤ 20 := by
  intro R δ
  let r := dysonResidueRadialCutoff x u₂ v₂ P
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hEps := inverse_square_phase_cutoff_mem hP1
  obtain ⟨hR,hScaleR⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr,hScaler⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hH₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hCond := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv₁ k₁
    (hBand₁.trans (by norm_num))
  have hRSmall := (phase_radius_budget_of_conditioning hP hH₁ hv₁ hR.le hScaleR hCond).1
  have hV := dysonSaddle_height_le_commonCap x ht hv₁ hMass₁ hP0.le hN hT
  have hRP : R ≤ P := by dsimp only [R];linarith only [hRSmall,hV,hv₁]
  have hκr : ‖dysonSaddleHessian x u₂ v₂‖ ≤ 2*P :=
    (norm_dysonSaddleHessian_le x ht hv₂ hMass₂).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ) ≤ 2))
  have hrLower := inverse_square_le_morse_phase_radius hP1 hr.le hκr hScaler
  have hCompare := dyson_nearby_residue_cutoff_budgets x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hInv hShift hCenters
  have hWNorm := norm_dyson_small_ascent_point_le_three_commonCap x ht hv₁ hMass₁ rfl k₁ hBand₁
    hP hN hT hInv ha hq hCore hw hW
  have hZNorm := norm_dyson_small_ascent_point_le_three_commonCap x ht hv₂ hMass₂ rfl k₂ hBand₂
    hP hN hT hInv hb hEps.1.le (le_refl _) hz hZ
  have hUp : ‖z-w‖ ≤ 6*P := (norm_sub_le z w).trans (by linarith only [hWNorm,hZNorm])
  have hLow : r/10 ≤ ‖z-w‖ := hGap.trans (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z-w))
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hNe)) ht
  have hδP := small_observation_window_scaled_shift_budget hP2 ht hInv hShift
  exact ⟨scaled_first_primitive_radius_log_budget hP2 hR.le hRP hCompare.2.2.1 hrLower hδ hδP hLow hUp,
    plain_first_primitive_radius_budget hCompare.2.2.1 hr hLow⟩

end
end AggarwalHuang
