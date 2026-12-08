import AggarwalHuang.ExponentialQuarticPoleMoment

/-! # A genuine far-phase envelope for the repeated-pole tube integral -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem tube_far_log_square_bound {P q L : ℝ} (hP : 1000000 ≤ P) (hq : 0 ≤ q)
    (hL : |L| ≤ 2*Real.log 3072+26*Real.log P+Real.log 2+11*q) :
    384*(1+L^2) ≤ 1000000000000*(Real.log P)^2*(1+q)^2 := by
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hLog : (1/2:ℝ) ≤ Real.log P := dyson_log_two_le_log_count hP2
  have hLog0 : 0 ≤ Real.log P := by linarith only [hLog]
  have h2 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP2
  have h3072 : Real.log 3072 ≤ 12*Real.log P := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3072) (by norm_num : (3072:ℝ) ≤ 2^12)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,h2]
  let H := Real.log P*(1+q)
  have hMixed := mul_nonneg (sub_nonneg.mpr hLog) hq
  have hBound : |L| ≤ 100*H := by
    dsimp only [H]
    nlinarith only [hL,h3072,h2,hLog,hMixed,hq]
  have hH : (1/2:ℝ) ≤ H := by
    have hProd := mul_nonneg hLog0 hq
    dsimp only [H]
    linarith only [hLog,hProd]
  have hSquare := pow_le_pow_left₀ (abs_nonneg L) hBound 2
  rw [sq_abs] at hSquare
  have hHSquare := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hH 2
  have hIdentity : H^2=(Real.log P)^2*(1+q)^2 := by dsimp only [H];ring
  calc
    _ ≤ 1000000000000*H^2 := by nlinarith only [hSquare,hHSquare]
    _ = _ := by rw [hIdentity];ring

theorem exponential_tube_far_majorant_integrable_integral_norm_le {P r : ℝ}
    (hP : 1000000 ≤ P) (hr : 0 < r) (F : ℝ → ℂ)
    (hF : AEStronglyMeasurable F ((volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))))
    (hBound : ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹)),
      ‖F q‖ ≤ 1000000000000*(Real.log P)^2*Real.exp (-q)*(1+q⁻¹)*(1+q)^2/r) :
    IntegrableOn F (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),‖F q‖) ≤ 1000000000000000*(Real.log P)^3/r := by
  let ε := (P^2)⁻¹
  let Q := 100*ε
  let A := 1000000000000*(Real.log P)^2/r
  let μ := (volume : Measure ℝ).restrict (Ioi Q)
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hA : 0 ≤ A := by dsimp only [A];positivity
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  have hSub : Ioi Q ⊆ Ioi ε := by
    intro q hq
    have h : ε ≤ Q := by dsimp only [Q];linarith only [hε]
    exact h.trans_lt hq
  have hFull := integrableOn_exponentialQuarticPoleWeight hε
  have hGI : Integrable exponentialQuarticPoleWeight μ := hFull.mono_set hSub
  have hGB : (∫ q,exponentialQuarticPoleWeight q ∂μ) ≤ 182*Real.log P := by
    have hMono := setIntegral_mono_set hFull
      ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => exponentialQuarticPoleWeight_nonneg (hε.trans hq).le)
      (ae_of_all _ fun _ h => hSub h)
    exact hMono.trans (integral_exponentialQuarticPoleWeight_le_log hP2)
  have hMI : Integrable (fun q => A*exponentialQuarticPoleWeight q) μ := hGI.const_mul A
  have hDom : ∀ᵐ q ∂μ,‖F q‖ ≤ A*exponentialQuarticPoleWeight q := by
    filter_upwards [hBound,ae_restrict_mem measurableSet_Ioi] with q hq hqMem
    have hq0 : 0 < q := (hε.trans (hSub hqMem))
    have hPower : (1+q)^2 ≤ (1+q)^4 := pow_le_pow_right₀ (by linarith only [hq0]) (by norm_num)
    have hPow := mul_le_mul_of_nonneg_left hPower
      (by positivity : 0 ≤ A*Real.exp (-q)*(1+q⁻¹))
    apply hq.trans
    convert hPow using 1 <;> dsimp only [A,exponentialQuarticPoleWeight] <;> ring
  have hFI : Integrable F μ := hMI.mono' hF hDom
  have hCompare := integral_mono_ae hFI.norm hMI hDom
  rw [integral_const_mul] at hCompare
  have hScale := mul_le_mul_of_nonneg_left hGB hA
  have hPos : 0 ≤ (Real.log P)^3/r := by positivity
  refine ⟨hFI,?_⟩
  have hFinal := hCompare.trans hScale
  change (∫ q,‖F q‖ ∂μ) ≤ _
  dsimp only [A] at hFinal
  apply hFinal.trans
  have hBudget := mul_le_mul_of_nonneg_right (by norm_num : (182000000000000:ℝ) ≤ 1000000000000000) hPos
  convert hBudget using 1 <;> ring

theorem exponential_tube_far_majorant_integrable_integral_norm_le_of_scaled_bound {P r : ℝ}
    (hP : 1000000 ≤ P) (hr : 0 < r) (F : ℝ → ℂ)
    (hF : AEStronglyMeasurable F ((volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))))
    (hBound : ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹)),
      r*‖F q‖ ≤ 1000000000000*(Real.log P)^2*Real.exp (-q)*(1+q⁻¹)*(1+q)^2) :
    IntegrableOn F (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),‖F q‖) ≤ 1000000000000000*(Real.log P)^3/r := by
  apply exponential_tube_far_majorant_integrable_integral_norm_le hP hr F hF
  filter_upwards [hBound] with q hq
  exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hq)

theorem exponential_tube_far_majorant_integrable_integral_norm_le_of_pointwise {P r : ℝ}
    (hP : 1000000 ≤ P) (hr : 0 < r) (F : ℝ → ℂ)
    (hF : AEStronglyMeasurable F ((volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))))
    (hBound : ∀ q ∈ Ioi (100*(P^2)⁻¹),
      r*‖F q‖ ≤ 1000000000000*(Real.log P)^2*Real.exp (-q)*(1+q⁻¹)*(1+q)^2) :
    IntegrableOn F (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),‖F q‖) ≤ 1000000000000000*(Real.log P)^3/r := by
  exact exponential_tube_far_majorant_integrable_integral_norm_le_of_scaled_bound hP hr F hF
    ((ae_restrict_mem measurableSet_Ioi).mono hBound)

end
end AggarwalHuang
