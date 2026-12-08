import AggarwalHuang.RadialPhaseBranchRealEnds

/-! # The right real end in the quadratic phase coordinate -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

theorem tendsto_dysonRadialPhaseBranch_right_real_end
    (S : ℝ → ℂ) (hS : Continuous S) {H : ℝ} (hH : 0 < H)
    (hRight : Tendsto (fun r => (S r).re) atTop atTop) (s : ℂ) :
    Tendsto (fun q =>
      (positiveCurveExtension (dysonRadialPhaseBranch S hS H) s q).re) atTop atTop := by
  have hEnd := hRight.comp (tendsto_radial_phase_sqrt_atTop hH)
  apply hEnd.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  change (S (Real.sqrt (2*q/H))).re=
    (positiveCurveExtension (dysonRadialPhaseBranch S hS H) s q).re
  rw [positiveCurveExtension_of_pos _ s hq]
  rfl

end
end AggarwalHuang
