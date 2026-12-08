import AggarwalHuang.HalfQuarticLargeEndpointTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Vanishing logarithmic tails under polynomial endpoint growth -/
namespace AggarwalHuang
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem tendsto_halfQuartic_large_endpoint_tail_of_polynomial_growth
    {α : Type*} {l : Filter α} (R c C : α → ℝ)
    (hR : Tendsto R l atTop) {A B : ℝ}
    (p d : ℕ)
    (hParameters : ∀ᶠ q in l,1 ≤ c q ∧ 0 ≤ C q ∧
      C q ≤ A*(R q)^p ∧ c q ≤ B*(R q)^d) :
    (∀ᶠ q in l,IntegrableOn (fun r => halfExponentialQuarticPoleWeight r*
      (C q+11*r+|Real.log (|r-c q|)|)) (Ioi (R q)) volume) ∧
    Tendsto (fun q => ∫ r in Ioi (R q),halfExponentialQuarticPoleWeight r*
      (C q+11*r+|Real.log (|r-c q|)|)) l (𝓝 0) := by
  have hPow (k : ℕ) : Tendsto (fun q => (R q)^k*Real.exp (-R q/4)) l (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (k:ℝ) (1/4) (by norm_num)).comp hR
    apply h.congr'
    exact Eventually.of_forall fun q => by
      change (R q)^(k:ℝ)*Real.exp (-(1/4:ℝ)*R q)=(R q)^k*Real.exp (-R q/4)
      rw [Real.rpow_natCast]
      rw [show -(1/4:ℝ)*R q= -R q/4 by ring]
  let F := fun q => (200000*A*(R q)^p+352000000+
    1000000000000*B^6*(R q)^(d*6))*Real.exp (-R q/4)
  have hF : Tendsto F l (𝓝 0) := by
    have h := (((hPow p).const_mul (200000*A)).add
      ((hPow 0).const_mul 352000000)).add
        ((hPow (d*6)).const_mul (1000000000000*B^6))
    simp only [mul_zero,add_zero,pow_zero,one_mul] at h
    apply h.congr'
    exact Eventually.of_forall fun q => by dsimp only [F];ring
  have hL1 : ∀ᶠ q in l,IntegrableOn (fun r => halfExponentialQuarticPoleWeight r*
      (C q+11*r+|Real.log (|r-c q|)|)) (Ioi (R q)) volume := by
    filter_upwards [hParameters,hR.eventually_ge_atTop 1] with q hQ hQR
    exact (halfQuartic_large_endpoint_tail_integrable_integral_le hQR hQ.1 hQ.2.1).1
  refine ⟨hL1,squeeze_zero' ?_ ?_ hF⟩
  · filter_upwards [hParameters,hR.eventually_ge_atTop 1] with q hQ hQR
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := ((zero_lt_one.trans_le hQR).trans hr).le
    exact mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hr0)
      (add_nonneg (add_nonneg hQ.2.1 (mul_nonneg (by norm_num) hr0)) (abs_nonneg _))
  · filter_upwards [hParameters,hR.eventually_ge_atTop 1] with q hQ hQR
    have hTail := (halfQuartic_large_endpoint_tail_integrable_integral_le hQR hQ.1 hQ.2.1).2
    have hc6 := pow_le_pow_left₀ (zero_le_one.trans hQ.1) hQ.2.2.2 6
    rw [mul_pow,←pow_mul] at hc6
    have hCoef : 200000*C q+352000000+1000000000000*(c q)^6 ≤
        200000*A*(R q)^p+352000000+1000000000000*B^6*(R q)^(d*6) := by
      nlinarith only [hQ.2.2.1,hc6]
    exact hTail.trans (mul_le_mul_of_nonneg_right hCoef (Real.exp_nonneg _))

end
end AggarwalHuang
