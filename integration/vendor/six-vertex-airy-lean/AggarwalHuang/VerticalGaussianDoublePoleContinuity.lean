import AggarwalHuang.VerticalContourIntegrationByParts
import AggarwalHuang.VerticalGraphEntire
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the separated vertical Gaussian double-pole integral
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 800000

theorem continuousAt_integral_gaussian_vertical_doublePole (p : Polynomial ℂ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) {z : ℂ} (hz : z.re < c) :
    ContinuousAt (fun z : ℂ => ∫ y : ℝ,
      gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/(verticalLinePoint c y-z)^2) z := by
  let F := gaussianInverseHeatIntegrand p t E
  let δ := (c-z.re)/2
  have hδ : 0 < δ := by dsimp only [δ];linarith only [hz]
  have hMid : z.re < (c+z.re)/2 := by linarith only [hz]
  have hNear : ∀ᶠ w : ℂ in 𝓝 z,w.re < (c+z.re)/2 :=
    Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds hMid)
  change Tendsto (fun w : ℂ => ∫ y : ℝ,F (verticalLinePoint c y)/(verticalLinePoint c y-w)^2)
    (𝓝 z) (𝓝 (∫ y : ℝ,F (verticalLinePoint c y)/(verticalLinePoint c y-z)^2))
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖F (verticalLinePoint c y)‖/δ^2)
  · filter_upwards [hNear] with w hw
    have hc : c ≠ w.re := ne_of_gt (by linarith only [hw,hz])
    exact (integrable_gaussianInverseHeatIntegrand_div_vertical p ht E c w hc 2).aestronglyMeasurable
  · filter_upwards [hNear] with w hw
    exact ae_of_all _ fun y => by
      have hDen : δ ≤ ‖verticalLinePoint c y-w‖ := by
        have h := Complex.re_le_norm (verticalLinePoint c y-w)
        simp only [Complex.sub_re,verticalLinePoint_re] at h
        dsimp only [δ]
        linarith only [h,hw]
      rw [norm_div,norm_pow]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ)
        (pow_le_pow_left₀ hδ.le hDen 2)
  · have hV : Integrable (fun y => gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)) volume :=
      integrable_gaussianInverseHeatIntegrand_vertical p ht E c
    exact hV.norm.div_const (δ^2)
  · have hC (y : ℝ) : Tendsto (fun w : ℂ =>
        F (verticalLinePoint c y) / (verticalLinePoint c y-w)^2) (𝓝 z)
        (𝓝 (F (verticalLinePoint c y) / (verticalLinePoint c y-z)^2)) := by
      have hNo : verticalLinePoint c y-z ≠ 0 := by
        intro he
        have h := congrArg Complex.re he
        simp only [Complex.sub_re,verticalLinePoint_re,Complex.zero_re] at h
        exact hz.ne (sub_eq_zero.mp h).symm
      have hD : ContinuousAt (fun w : ℂ => verticalLinePoint c y - w) z :=
        continuousAt_const.sub continuousAt_id
      have hNum : ContinuousAt (fun _ : ℂ => F (verticalLinePoint c y)) z := continuousAt_const
      have hQuot : ContinuousAt (fun w : ℂ =>
          F (verticalLinePoint c y) / (verticalLinePoint c y - w)^2) z :=
        hNum.div (hD.pow 2) (pow_ne_zero 2 hNo)
      exact hQuot.tendsto
    exact ae_of_all volume hC

end

end AggarwalHuang
