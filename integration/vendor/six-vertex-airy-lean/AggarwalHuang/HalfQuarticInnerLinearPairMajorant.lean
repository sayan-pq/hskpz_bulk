import AggarwalHuang.HalfExponentialQuarticPairMajorant
import AggarwalHuang.HalfQuarticFirstMoment

/-! # The full far-quadrant quartic pole weight with an inner linear moment -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 900000

theorem halfQuartic_inner_linear_pair_integrable_integral_norm_le {P A C D : ℝ}
    (hP : 2 ≤ P) (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) {F : ℝ×ℝ → ℂ}
    (hFM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict
      (Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹))))
    (hDom : ∀ p ∈ Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹),‖F p‖ ≤
      A*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2*(C+D*p.1)) :
    IntegrableOn F (Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹),‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        36000000*A*C*(Real.log P)^2+1500000000*A*D*Real.log P := by
  let ε := (P^2)⁻¹
  let μ := (volume : Measure ℝ).restrict (Ioi ε)
  let w := halfExponentialQuarticPoleWeight
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hP,sq_nonneg (P-2)])
  have hWI : Integrable w μ := (halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1).1
  have hWQ := halfQuartic_first_moment_integrable_integral_le
  have hSub : Ioi ε ⊆ Ioi (0:ℝ) := fun q hq => hε.trans hq
  have hQI : Integrable (fun q => w q*q) μ := hWQ.1.mono_set hSub
  have hQB : (∫ q,w q*q ∂μ) ≤ 250000 :=
    (setIntegral_mono_set hWQ.1
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
          exact mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hq.le) hq.le)
      (ae_of_all _ fun _ hmem => hSub hmem)).trans hWQ.2
  let M := fun p : ℝ×ℝ => A*C*(w p.1*w p.2)+A*D*((w p.1*p.1)*w p.2)
  have hMI : Integrable M (μ.prod μ) :=
    ((hWI.mul_prod hWI).const_mul (A*C)).add ((hQI.mul_prod hWI).const_mul (A*D))
  have hAE : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p ∈ Ioi ε ×ˢ Ioi ε := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hBound : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,‖F p‖ ≤ M p := hAE.mono fun p hp =>
    (hDom p hp).trans_eq (by dsimp only [M];ring)
  have hMeas : AEStronglyMeasurable F (μ.prod μ) := by
    simpa only [μ,ε,Measure.prod_restrict] using hFM
  have hFI : Integrable F (μ.prod μ) := hMI.mono' hMeas hBound
  have hComp := integral_mono_ae hFI.norm hMI hBound
  have hEq : (∫ p,M p ∂μ.prod μ)=A*C*(∫ q,w q ∂μ)^2+
      A*D*(∫ q,w q*q ∂μ)*(∫ q,w q ∂μ) := by
    rw [integral_add ((hWI.mul_prod hWI).const_mul (A*C)) ((hQI.mul_prod hWI).const_mul (A*D)),
      integral_const_mul,integral_const_mul,
      integral_prod_mul (f:=w) (g:=w),integral_prod_mul (f:=fun q => w q*q) (g:=w)]
    ring
  rw [hEq] at hComp
  have hWB : (∫ q,w q ∂μ) ≤ 6000*Real.log P := halfExponentialQuarticPoleWeight_integral_le_log hP
  have hW0 : 0 ≤ ∫ q,w q ∂μ := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le)
  have hQ0 : 0 ≤ ∫ q,w q*q ∂μ := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact mul_nonneg (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le) (hε.trans hq).le)
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hSq := (sq_le_sq₀ hW0 (by positivity : 0 ≤ 6000*Real.log P)).mpr hWB
  have hProd := mul_le_mul hQB hWB hW0 (by norm_num : (0:ℝ) ≤ 250000)
  have hFinal := hComp.trans (add_le_add
    (mul_le_mul_of_nonneg_left hSq (mul_nonneg hA hC))
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hProd (mul_nonneg hA hD)))
  refine ⟨by simpa only [μ,ε,Measure.prod_restrict,IntegrableOn] using hFI,?_⟩
  have hResult : (∫ p,‖F p‖ ∂μ.prod μ) ≤
      36000000*A*C*(Real.log P)^2+1500000000*A*D*Real.log P :=
    hFinal.trans_eq (by ring)
  simpa only [μ,ε,Measure.prod_restrict] using hResult

end
end AggarwalHuang
