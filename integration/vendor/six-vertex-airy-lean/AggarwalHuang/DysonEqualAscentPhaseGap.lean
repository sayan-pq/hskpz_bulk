import AggarwalHuang.DysonCriticalPhaseValueContinuity
import AggarwalHuang.DysonPhasePairLogDistance

/-! # Equal positive phase levels at two observations retain a real phase gap -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 700000

theorem dyson_critical_real_phase_first_order_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hab : a ≤ b) :
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    |(finiteDysonPhase t a x s₁).re-(finiteDysonPhase t b x s₂).re-
      ((b-a)/t)*(s₂.re-(a+b)/2)| ≤ ((b-a)/t)*|s₁.re-s₂.re| := by
  intro s₁ s₂
  let W (E : ℝ) := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (E:ℂ)
  have hWa : W a=s₁ := by
    dsimp only [W,s₁]
    rw [←hGraph₁]
    exact stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁
  have hWb : W b=s₂ := by
    dsimp only [W,s₂]
    rw [←hGraph₂]
    exact stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂
  have hMinA := re_finiteDysonPhase_boundary_subordination_min_at x ht a b
  have hMinB := re_finiteDysonPhase_boundary_subordination_min_at x ht b a
  change (finiteDysonPhase t a x (W a)).re ≤ (finiteDysonPhase t a x (W b)).re at hMinA
  change (finiteDysonPhase t b x (W b)).re ≤ (finiteDysonPhase t b x (W a)).re at hMinB
  rw [hWa,hWb] at hMinA hMinB
  have hObs₁ := congrArg Complex.re (finiteDysonPhase_observation_sub x ht a b s₁)
  have hObs₂ := congrArg Complex.re (finiteDysonPhase_observation_sub x ht a b s₂)
  simp only [Complex.sub_re,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_div,zero_mul,sub_zero] at hObs₁ hObs₂
  have hSlope : 0 ≤ (b-a)/t := div_nonneg (sub_nonneg.mpr hab) ht.le
  have hAbs : -|s₁.re-s₂.re| ≤ s₁.re-s₂.re := neg_abs_le _
  have hMul := mul_le_mul_of_nonneg_left hAbs hSlope
  have hNonneg : 0 ≤ (b-a)/t*|s₁.re-s₂.re| := mul_nonneg hSlope (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> nlinarith only [hObs₁,hObs₂,hMinA,hMinB,hMul,hNonneg]

theorem dyson_equal_ascent_phase_real_gap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b q : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hab : a ≤ b) (z₁ z₂ : ℂ)
    (hPhase₁ : finiteDysonPhase t a x z₁=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q:ℂ))
    (hPhase₂ : finiteDysonPhase t b x z₂=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ)) :
    ((b-a)/t)*|z₂.re-u₂| ≤
      |(finiteDysonPhase t a x z₁).re-(finiteDysonPhase t a x z₂).re|+
        ((b-a)/t)*‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ := by
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let E := (finiteDysonPhase t a x s₁).re-(finiteDysonPhase t b x s₂).re-
    ((b-a)/t)*(u₂-(a+b)/2)
  let A := (finiteDysonPhase t a x z₁).re-(finiteDysonPhase t a x z₂).re
  have hFirst := dyson_critical_real_phase_first_order_bound x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hab
  dsimp only at hFirst
  simp only [stieltjesSpectralPoint_re] at hFirst
  change |E| ≤ ((b-a)/t)*|u₁-u₂| at hFirst
  have hRe₁ := congrArg Complex.re hPhase₁
  have hRe₂ := congrArg Complex.re hPhase₂
  simp only [Complex.add_re,Complex.ofReal_re] at hRe₁ hRe₂
  have hObs := congrArg Complex.re (finiteDysonPhase_observation_sub x ht a b z₂)
  simp only [Complex.sub_re,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_div,zero_mul,sub_zero] at hObs
  have hId : ((b-a)/t)*(z₂.re-u₂)=E-A := by
    dsimp only [E,A,s₁,s₂]
    nlinarith only [hRe₁,hRe₂,hObs]
  have hSlope : 0 ≤ (b-a)/t := div_nonneg (sub_nonneg.mpr hab) ht.le
  have hReal : |u₁-u₂| ≤ ‖s₁-s₂‖ := by
    simpa only [s₁,s₂,Complex.sub_re,stieltjesSpectralPoint_re] using Complex.abs_re_le_norm (s₁-s₂)
  calc
    _ = |((b-a)/t)*(z₂.re-u₂)| := by rw [abs_mul,abs_of_nonneg hSlope]
    _ = |E-A| := by rw [hId]
    _ ≤ |E|+|A| := abs_sub _ _
    _ ≤ ((b-a)/t)*|u₁-u₂|+|A| := add_le_add_left hFirst _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hReal hSlope
      dsimp only [A]
      linarith only [h]

end
end AggarwalHuang
