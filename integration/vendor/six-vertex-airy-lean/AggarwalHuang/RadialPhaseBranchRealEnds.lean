import AggarwalHuang.DysonRadialPhaseBranch
import AggarwalHuang.DysonSignedRadialEnds

/-! # Real end limits survive passage to the quadratic phase coordinate -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

theorem tendsto_radial_phase_sqrt_atTop {H : ℝ} (hH : 0 < H) :
    Tendsto (fun q : ℝ => Real.sqrt (2*q/H)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [eventually_ge_atTop (H*M^2/2)] with q hq
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hH).mpr
  nlinarith only [hq]

theorem tendsto_dysonRadialPhaseBranch_left_real_end
    (S : ℝ → ℂ) (hS : Continuous S) {H : ℝ} (hH : 0 < H)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) (s : ℂ) :
    let W := dysonRadialPhaseBranch (fun r => S (-r))
      (hS.comp continuous_neg) H
    Tendsto (fun q => (positiveCurveExtension W s q).re) atTop atBot := by
  intro W
  have hRoot := tendsto_radial_phase_sqrt_atTop hH
  have hEnd := hLeft.comp (tendsto_neg_atTop_atBot.comp hRoot)
  apply hEnd.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  change (S (-Real.sqrt (2*q/H))).re=(positiveCurveExtension W s q).re
  rw [positiveCurveExtension_of_pos W s hq]
  rfl

end
end AggarwalHuang
