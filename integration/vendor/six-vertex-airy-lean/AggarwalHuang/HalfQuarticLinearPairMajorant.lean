import AggarwalHuang.HalfExponentialQuarticPairMajorant
import AggarwalHuang.HalfQuarticFirstMoment

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem halfQuartic_linear_pair_integrable_integral_norm_le {P A L : ℝ}
    (hP : 2 ≤ P) (hA : 0 ≤ A) (hL : 0 ≤ L) {F : ℝ×ℝ → ℂ}
    (hFM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict
      (Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹))))
    (hDom : ∀ p ∈ Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹),‖F p‖ ≤
      A*(L+p.1+p.2)*halfExponentialQuarticPoleWeight p.1*halfExponentialQuarticPoleWeight p.2) :
    IntegrableOn F (Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹),‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        A*(36000000*L*(Real.log P)^2+3000000000*Real.log P) := by
  let ε := (P^2)⁻¹
  let μ := (volume : Measure ℝ).restrict (Ioi ε)
  let w := halfExponentialQuarticPoleWeight
  let w₁ := fun q : ℝ => w q*q
  let M := fun p : ℝ×ℝ => A*(L*(w p.1*w p.2)+(w₁ p.1*w p.2)+(w p.1*w₁ p.2))
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hP,sq_nonneg (P-2)])
  have hWI : Integrable w μ := (halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1).1
  obtain ⟨hFirstI,hFirstB⟩ := halfQuartic_first_moment_integrable_integral_le
  have hSub : Ioi ε ⊆ Ioi (0:ℝ) := fun q hq => hε.trans hq
  have hFirst : Integrable w₁ μ := hFirstI.mono_set hSub
  have hFirstCut : (∫ q,w₁ q ∂μ) ≤ 250000 :=
    (setIntegral_mono_set hFirstI ((ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
      mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hq.le) hq.le) hSub.eventuallyLE).trans hFirstB
  have hMajor : Integrable M (μ.prod μ) := by
    exact ((((hWI.mul_prod hWI).const_mul L).add (hFirst.mul_prod hWI)).add (hWI.mul_prod hFirst)).const_mul A
  have hMeas : AEStronglyMeasurable F (μ.prod μ) := by
    simpa only [μ,Measure.prod_restrict,ε] using hFM
  have hAE : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p ∈ Ioi ε ×ˢ Ioi ε := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hBound : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,‖F p‖ ≤ M p := by
    filter_upwards [hAE] with p hp
    exact (hDom p hp).trans_eq (by dsimp only [M,w₁,w];ring)
  have hI : Integrable F (μ.prod μ) := hMajor.mono' hMeas hBound
  have hCmp := integral_mono_ae hI.norm hMajor hBound
  have hAdd1 := integral_add ((hWI.mul_prod hWI).const_mul L) (hFirst.mul_prod hWI)
  have hAdd2 := integral_add (((hWI.mul_prod hWI).const_mul L).add (hFirst.mul_prod hWI)) (hWI.mul_prod hFirst)
  simp only [Pi.add_apply] at hAdd1 hAdd2
  have hMIntegral : (∫ p,M p ∂μ.prod μ)=
      A*(L*(∫ q,w q ∂μ)^2+2*(∫ q,w₁ q ∂μ)*(∫ q,w q ∂μ)) := by
    dsimp only [M]
    rw [integral_const_mul,hAdd2,hAdd1,integral_const_mul,integral_prod_mul,integral_prod_mul,integral_prod_mul]
    ring
  have hW0 : 0 ≤ ∫ q,w q ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le)
  have hWB : (∫ q,w q ∂μ) ≤ 6000*Real.log P := halfExponentialQuarticPoleWeight_integral_le_log hP
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hSq := (sq_le_sq₀ hW0 (mul_nonneg (by norm_num) hLog)).mpr hWB
  have hProd := mul_le_mul_of_nonneg_right hFirstCut hW0
  have hScale := mul_le_mul_of_nonneg_left hWB (by norm_num : (0:ℝ) ≤ 250000)
  rw [hMIntegral] at hCmp
  have hBudget : L*(∫ q,w q ∂μ)^2+2*(∫ q,w₁ q ∂μ)*(∫ q,w q ∂μ) ≤
      36000000*L*(Real.log P)^2+3000000000*Real.log P := by
    have hSqL := mul_le_mul_of_nonneg_left hSq hL
    nlinarith only [hSqL,hProd,hScale]
  have hFinal := hCmp.trans (mul_le_mul_of_nonneg_left hBudget hA)
  constructor
  · simpa only [μ,Measure.prod_restrict,ε,IntegrableOn] using hI
  · simpa only [μ,Measure.prod_restrict,ε] using hFinal

end
end AggarwalHuang
