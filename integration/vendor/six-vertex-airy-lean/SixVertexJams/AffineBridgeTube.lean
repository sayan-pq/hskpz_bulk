import SixVertexJams.BrownianBridgeWall
import SixVertexJams.BrownianTube

namespace SixVertexJams.Brownian

open Set MeasureTheory

noncomputable section

theorem affineUnitBridgeMeasure_tube_pos {c : ℝ} (hc : 0 < c) (x y : ℝ) (f : UnitPath)
    (hx : f unitTimeZero = x) (hy : f unitTimeOne = y) {ε : ℝ} (hε : 0 < ε) :
    0 < affineUnitBridgeMeasure c x y (Metric.ball f ε) := by
  let g : UnitPath := c⁻¹ • (f - unitChord x y)
  have h0 : g unitTimeZero = 0 := by
    simp only [g, ContinuousMap.smul_apply, ContinuousMap.sub_apply, unitChord_zero, hx, sub_self, smul_zero]
  have h1 : g unitTimeOne = 0 := by
    simp only [g, ContinuousMap.smul_apply, ContinuousMap.sub_apply, unitChord_one, hy, sub_self, smul_zero]
  have hf : unitChord x y + c • g = f := by
    simp only [g, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_sub_cancel]
  have h := brownianUnitBridgeMeasure_tube_pos g h0 h1 (div_pos hε hc)
  have hMap : Measurable (fun z : UnitPath => unitChord x y + c • z) :=
    (continuous_const.add (continuous_id.const_smul _)).measurable
  unfold affineUnitBridgeMeasure
  rw [Measure.map_apply hMap Metric.isOpen_ball.measurableSet]
  apply h.trans_le (measure_mono ?_)
  intro z hz
  change unitChord x y + c • z ∈ Metric.ball f ε
  rw [Metric.mem_ball, dist_eq_norm, ← hf, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc]
  have hZ : ‖z - g‖ < ε / c := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  exact (mul_comm c _).trans_lt ((lt_div_iff₀ hc).mp hZ)

end

end SixVertexJams.Brownian
