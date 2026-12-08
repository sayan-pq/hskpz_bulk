import AggarwalHuang.HalfExponentialQuarticPoleMoment
import Mathlib.MeasureTheory.Integral.Prod

/-! # Genuine logarithmic pair integrals for the half-decay quartic pole majorant -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 700000

theorem halfExponentialQuarticPair_integrable_integral_norm_le {P A : ℝ}
    (hP : 2 ≤ P) (hA : 0 ≤ A) {F : ℝ × ℝ → ℂ}
    (hFM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict
      (Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹))))
    (hDom : ∀ p ∈ Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹),‖F p‖ ≤
      A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2) :
    IntegrableOn F (Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹),‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        36000000*A*(Real.log P)^2 := by
  let ε := (P^2)⁻¹
  let μ := (volume : Measure ℝ).restrict (Ioi ε)
  let T := Ioi ε ×ˢ Ioi ε
  let w := halfExponentialQuarticPoleWeight
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hP,sq_nonneg (P-2)])
  have hWI : Integrable w μ := (halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1).1
  have hProd : Integrable (fun p : ℝ × ℝ => w p.1*w p.2) (μ.prod μ) := hWI.mul_prod hWI
  have hMajor : Integrable (fun p : ℝ × ℝ => A*w p.1*w p.2) (μ.prod μ) := by
    convert hProd.const_mul A using 1
    funext p
    ring
  have hMeas : AEStronglyMeasurable F (μ.prod μ) := by
    simpa only [μ,Measure.prod_restrict,ε] using hFM
  have hAE : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ,p ∈ T := by
    dsimp only [μ,T]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hBound : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ,‖F p‖ ≤ A*w p.1*w p.2 := hAE.mono hDom
  have hFI : Integrable F (μ.prod μ) := hMajor.mono' hMeas hBound
  have hIntegral := integral_mono_ae hFI.norm hMajor hBound
  have hEq : (∫ p : ℝ × ℝ,A*w p.1*w p.2 ∂μ.prod μ)=A*(∫ q,w q ∂μ)^2 := by
    rw [show (fun p : ℝ × ℝ => A*w p.1*w p.2)=fun p => A*(w p.1*w p.2) by funext p;ring,
      integral_const_mul,integral_prod_mul]
    ring
  rw [hEq] at hIntegral
  have hMoment : (∫ q,w q ∂μ) ≤ 6000*Real.log P := halfExponentialQuarticPoleWeight_integral_le_log hP
  have hMoment0 : 0 ≤ ∫ q,w q ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le
  have hLog : 0 ≤ 6000*Real.log P := by
    apply mul_nonneg (by norm_num)
    exact Real.log_nonneg (by linarith only [hP])
  have hSq := (sq_le_sq₀ hMoment0 hLog).mpr hMoment
  have hFinal := hIntegral.trans (mul_le_mul_of_nonneg_left hSq hA)
  constructor
  · simpa only [μ,Measure.prod_restrict,ε,IntegrableOn] using hFI
  · have hResult : (∫ p,‖F p‖ ∂μ.prod μ) ≤ 36000000*A*(Real.log P)^2 :=
      hFinal.trans_eq (by ring)
    simpa only [μ,Measure.prod_restrict,ε] using hResult

end
end AggarwalHuang
