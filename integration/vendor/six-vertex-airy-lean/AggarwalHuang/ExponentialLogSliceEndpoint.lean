import AggarwalHuang.ExponentialLineMajorant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated endpoint limits for exponentially weighted logarithmic slices
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem tendsto_exponential_log_slice_endpoint {a T : ℝ → ℂ} {z : ℂ} {C A B : ℝ}
    (hT : Tendsto T (𝓝[>] (0:ℝ)) (𝓝 z))
    (hAvoid : ∀ q : ℝ, 0 < q → a q ≠ z)
    (hMeas : ∀ r : ℝ, 0 < r → AEStronglyMeasurable
      (fun q => Real.exp (-q)*|Real.log ‖a q-T r‖|) positiveExponentialMeasure)
    (hBound : ∀ q r : ℝ, 0 < q → 0 < r → r < 1 →
      |Real.log ‖a q-T r‖| ≤ C+A*q+B*q^(-(1/2:ℝ))) :
    Tendsto (fun r : ℝ => ∫ q,Real.exp (-q)*|Real.log ‖a q-T r‖|
      ∂positiveExponentialMeasure) (𝓝[>] (0:ℝ))
      (𝓝 (∫ q,Real.exp (-q)*|Real.log ‖a q-z‖| ∂positiveExponentialMeasure)) := by
  apply tendsto_integral_filter_of_dominated_convergence (exponentialLineHalfMajorant C A B)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with r hr
    exact hMeas r hr.1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with r hr
    filter_upwards [ae_mem_positive_line] with q hq
    have h := mul_le_mul_of_nonneg_left (hBound q r hq hr.1 hr.2) (Real.exp_nonneg (-q))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))]
    dsimp only [exponentialLineHalfMajorant]
    nlinarith only [h]
  · exact integrable_exponentialLineHalfMajorant C A B
  · filter_upwards [ae_mem_positive_line] with q hq
    have hNorm : Tendsto (fun r => ‖a q-T r‖) (𝓝[>] (0:ℝ)) (𝓝 ‖a q-z‖) :=
      (tendsto_const_nhds.sub hT).norm
    have hLog := (Real.continuousAt_log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hAvoid q hq)))).tendsto.comp hNorm
    exact tendsto_const_nhds.mul hLog.abs

end

end AggarwalHuang
