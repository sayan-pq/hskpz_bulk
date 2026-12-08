import AggarwalHuang.VerticalGraphEntire
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Complex differentiation of a genuine L1 Cauchy integral off a vertical line -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

set_option maxHeartbeats 800000

theorem hasDerivAt_verticalLineCauchy_integral {H : ℝ → ℂ} (hH : Integrable H)
    (c : ℝ) {z : ℂ} (hz : c ≠ z.re) :
    HasDerivAt (fun ζ : ℂ => ∫ y,H y/(verticalLinePoint c y-ζ))
      (∫ y,H y/(verticalLinePoint c y-z)^2) z := by
  let δ := |c-z.re|/2
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hz)) (by norm_num)
  have hDen (ζ : ℂ) (hζ : ζ ∈ ball z δ) (y : ℝ) : δ ≤ ‖verticalLinePoint c y-ζ‖ := by
    have hNear : ‖ζ-z‖ < δ := by simpa only [mem_ball,dist_eq_norm] using hζ
    have hFar : |c-z.re| ≤ ‖verticalLinePoint c y-z‖ := by
      simpa only [Complex.sub_re,verticalLinePoint_re] using Complex.abs_re_le_norm (verticalLinePoint c y-z)
    have hTri : ‖verticalLinePoint c y-z‖ ≤ ‖verticalLinePoint c y-ζ‖+‖ζ-z‖ := by
      calc
        ‖verticalLinePoint c y-z‖=‖(verticalLinePoint c y-ζ)+(ζ-z)‖ := by congr 1;ring
        _ ≤ _ := norm_add_le _ _
    dsimp only [δ] at *
    linarith only [hNear,hFar,hTri]
  have hZBall : z ∈ ball z δ := mem_ball_self hδ
  have hLine : Continuous (verticalLinePoint c) := by unfold verticalLinePoint;fun_prop
  have hMeas (ζ : ℂ) : AEStronglyMeasurable (fun y : ℝ => H y/(verticalLinePoint c y-ζ)) volume :=
    (hH.aestronglyMeasurable.aemeasurable.div
      (hLine.sub continuous_const).measurable.aemeasurable).aestronglyMeasurable
  have hDerivativeMeas : AEStronglyMeasurable (fun y : ℝ => H y/(verticalLinePoint c y-z)^2) volume :=
    (hH.aestronglyMeasurable.aemeasurable.div
      ((hLine.sub continuous_const).pow 2).measurable.aemeasurable).aestronglyMeasurable
  have hInt : Integrable (fun y : ℝ => H y/(verticalLinePoint c y-z)) := by
    apply (hH.norm.div_const δ).mono' (hMeas z)
    exact ae_of_all _ fun y => by
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hDen z hZBall y)
  have hDiff (y : ℝ) (ζ : ℂ) (hζ : ζ ∈ ball z δ) :
      HasDerivAt (fun w : ℂ => H y/(verticalLinePoint c y-w))
        (H y/(verticalLinePoint c y-ζ)^2) ζ := by
    have hNo : verticalLinePoint c y-ζ ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hDen ζ hζ y))
    have h := (hasDerivAt_const ζ (H y)).div
      ((hasDerivAt_const ζ (verticalLinePoint c y)).sub (hasDerivAt_id ζ)) hNo
    convert h using 1 <;> first | rfl | simp [id_eq]
  have hBound (y : ℝ) (ζ : ℂ) (hζ : ζ ∈ ball z δ) :
      ‖H y / (verticalLinePoint c y - ζ)^2‖ ≤ ‖H y‖ / δ^2 := by
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le (hDen ζ hζ y) 2)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ)) (s := ball z δ)
    (F := fun ζ y => H y / (verticalLinePoint c y - ζ))
    (F' := fun ζ y => H y / (verticalLinePoint c y - ζ)^2)
    (bound := fun y => ‖H y‖ / δ^2) (ball_mem_nhds _ hδ)
    (Eventually.of_forall hMeas) hInt hDerivativeMeas
    (ae_of_all _ hBound) (hH.norm.div_const (δ^2)) (ae_of_all _ hDiff)).2

end
end AggarwalHuang
