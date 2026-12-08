import AggarwalHuang.DysonGeneralCountMean
import AggarwalHuang.ClosedDysonCountMomentLimit

/-! # The general count-mean bound also permits repeated sources -/
namespace AggarwalHuang
open Set Filter MeasureTheory
open SixVertexJams.Dyson
open scoped Topology
noncomputable section

set_option maxHeartbeats 800000

theorem eventually_source_bound_strictBridgeEndpointApprox {n : ℕ} (x : closedChamber n)
    {A : ℝ} (hX : ∀ i,|x.val i| ≤ A) :
    ∀ᶠ j in atTop,∀ i,|(strictBridgeEndpointApprox x j).val i| ≤ A+1 := by
  apply eventually_all.mpr
  intro i
  have hCoord := (tendsto_pi_nhds.mp (tendsto_strictBridgeEndpointApprox x)) i
  have hAbs := (continuous_abs.tendsto (x.val i)).comp hCoord
  exact (hAbs.eventually (Iio_mem_nhds (lt_of_le_of_lt (hX i) (lt_add_one A)))).mono
    fun _ hj => hj.le

theorem abs_closedDysonCountMean_error_le_commonCap {m : ℕ}
    {t A P : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hA : 0 ≤ A) (hX : ∀ i,|x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    ∀ s : ℝ,|closedDysonCountMean t x s-criticalCount m*ν.real (Ioi s)| ≤
      24*(Real.log 768+6*Real.log (10*P))+313 := by
  intro μ hμ hτ ν s
  have hP2 : 1 ≤ 2*P := by linarith only [hP]
  have hP2' : P ≤ 2*P := by linarith only [hP]
  have hAP2 : A+1 ≤ 2*P := by linarith only [hAP,hP]
  have hLimit := abs_closedDysonCountMean_sub_convolutionOpenTail_le_of_strictApprox
    ht (by norm_num : (0:ℝ) < 1) hτ x s (criticalCount m)
      (24*(Real.log 768+6*Real.log (10*P))+313)
  apply (by simpa only [Real.toNNReal_one,one_smul] using hLimit)
  filter_upwards [eventually_source_bound_strictBridgeEndpointApprox x hX] with j hj
  have h := abs_deformedDysonCountMean_error_le_commonCap ht (strictBridgeEndpointApprox x j)
    (show 0 ≤ A+1 by linarith only [hA]) hj hP2 (hN.trans hP2') (hT.trans hP2')
    (hInvT.trans hP2') hAP2 s
  simpa only [Real.toNNReal_one,one_smul,show (5:ℝ)*(2*P)=10*P by ring] using h


theorem abs_closedDysonCountMean_error_le_log_count {m : ℕ}
    {t A P D : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hA : 0 ≤ A) (hX : ∀ i,|x.val i| ≤ A) (hP : 1 ≤ P)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hAP : A ≤ P)
    (hNlarge : 2 ≤ criticalCount m) (hD : 1 ≤ D) (hScale : P ≤ (criticalCount m)^D) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    ∀ s : ℝ,|closedDysonCountMean t x s-criticalCount m*ν.real (Ioi s)| ≤
      4096*D*Real.log (criticalCount m) := by
  intro μ hμ hτ ν s
  exact (abs_closedDysonCountMean_error_le_commonCap ht x hA hX hP hN hT hInvT hAP s).trans
    (dyson_countMean_commonCap_prefactor_le_log_count hNlarge
      (lt_of_lt_of_le zero_lt_one hP) hD hScale)

theorem abs_closedDysonCountMean_error_le_polynomial_sources {m : ℕ}
    {t D : ℝ} (ht : 0 < t) (x : closedChamber (m+1))
    (hN : 2 ≤ criticalCount m) (hD : 1 ≤ D)
    (hX : ∀ i,|x.val i| ≤ (criticalCount m)^D)
    (hT : t ≤ (criticalCount m)^D) (hInvT : t⁻¹ ≤ (criticalCount m)^D) :
    let μ : Measure ℝ := dysonEmpiricalLaw x.val
    let hμ := dysonEmpiricalLaw_ne_zero x.val
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    ∀ s : ℝ,|closedDysonCountMean t x s-criticalCount m*ν.real (Ioi s)| ≤
      4096*D*Real.log (criticalCount m) := by
  have hOne : 1 ≤ criticalCount m := by linarith only [hN]
  have hCountPower : criticalCount m ≤ (criticalCount m)^D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne hD
  exact abs_closedDysonCountMean_error_le_log_count ht x
    (Real.rpow_nonneg (criticalCount_pos m).le _) hX (hOne.trans hCountPower)
    hCountPower hT hInvT le_rfl hN hD le_rfl


end
end AggarwalHuang
