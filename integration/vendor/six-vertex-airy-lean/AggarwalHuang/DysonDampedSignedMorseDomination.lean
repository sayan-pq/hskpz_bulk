import AggarwalHuang.DysonDampedSignedKernel
import AggarwalHuang.DampedMorseFarDomination

/-! # Independent reflection choices preserve the local Morse half-decay envelope -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1200000

theorem norm_damped_signed_morse_kernel_le_half_quartic {n : ℕ} (x : Fin n → ℝ)
    {t a b C C₀ q r R : ℝ} (hC : 11 ≤ C) (hq : 0 ≤ q) (hqUpper : q ≤ 100)
    (hr : 0 < r) (hR : 0 < R) {w v z₀ g₁ g₂ : ℂ}
    (hw : 0 < w.im) (hv : 0 < v.im) (hD : 0 < ‖w-v‖)
    (hData : ExponentialCutFarGeometryData ((a-b)/t) C₀ C (C+11*(q+r)) (1+(q+r)/4) w v z₀)
    (hPhase : (finiteDysonPhase t a x w-finiteDysonPhase t b x v-((((a-b)/t)*(a+b)/2:ℝ):ℂ)).re=C₀-q-r)
    (hPair : R*dysonBandPhaseInverseRadius r*‖g₁‖*‖g₂‖/‖w-v‖^2 ≤ (4*C*(1+r))^2)
    (e f : Bool) :
    ‖dysonConjugateIf e g₁*dysonConjugateIf f g₂*
      Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e w)-
        finiteDysonPhase t b x (dysonConjugateIf f v)-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*
      exponentialArmLogCut ((a-b)/t) (dysonConjugateIf e w) (dysonConjugateIf f v) z₀/
      (dysonConjugateIf e w-dysonConjugateIf f v)^2‖ ≤
      (232704*Real.exp 2*C^3/R)*halfExponentialQuarticPoleWeight r := by
  let sw := dysonConjugateIf e w
  let sv := dysonConjugateIf f v
  let δ := (a-b)/t
  let U := finiteDysonPhase t a x sw-((δ*(a+b)/2:ℝ):ℂ)
  let V := finiteDysonPhase t b x sv
  have hPhase' : (U-V).re=C₀-q-r := by
    dsimp only [U,V]
    simp only [Complex.sub_re]
    rw [re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hw e,
      re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hv f]
    convert hPhase using 1
    simp only [Complex.sub_re]
    ring
  have hDist := norm_sub_le_signed_sub_of_upper hw hv e f
  have hNum : 0 ≤ R*dysonBandPhaseInverseRadius r*‖g₁‖*‖g₂‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hR.le (dysonBandPhaseInverseRadius_pos hr).le) (norm_nonneg _)) (norm_nonneg _)
  have hDivide := div_le_div_of_nonneg_left hNum (sq_pos_of_pos hD)
    (pow_le_pow_left₀ (norm_nonneg _) hDist 2)
  have hSignedPair := hDivide.trans hPair
  have h := norm_damped_morse_far_kernel_le_half_quartic hC hq hqUpper hr hR
    (g₁:=dysonConjugateIf e g₁) (g₂:=dysonConjugateIf f g₂)
    (hData.conjugateIf e f) hPhase' (by simpa only [norm_dysonConjugateIf] using hSignedPair)
  have hExp : U-V=finiteDysonPhase t a x sw-finiteDysonPhase t b x sv-((δ*(a+b)/2:ℝ):ℂ) := by
    dsimp only [U,V];ring
  rw [hExp] at h
  exact h

end
end AggarwalHuang
