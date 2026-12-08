import SixVertexJams.DysonBridgeMarginal

/-!
# Reversal of a fixed-time Dyson bridge marginal
-/

namespace AggarwalHuang

open Matrix Filter MeasureTheory Set SixVertexJams.Dyson
open scoped Topology

noncomputable section

private theorem heatMatrix_swap {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) :
    heatMatrix t y x = (heatMatrix t x y).transpose := by
  ext i j
  simp only [heatMatrix,Matrix.transpose_apply,heatDensity]
  rw [show (x j-y i)^2 = (y i-x j)^2 by ring]

private theorem normalizedHeatKernel_swap_strict {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    normalizedHeatKernel t x y = normalizedHeatKernel t y x := by
  rw [normalizedHeatKernel_eq_det_div ht.ne' hx hy,
    normalizedHeatKernel_eq_det_div ht.ne' hy hx,heatMatrix_swap t x y,Matrix.det_transpose,
    mul_comm (Matrix.vandermonde y).det]

theorem normalizedHeatKernel_swap {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y) :
    normalizedHeatKernel t x y = normalizedHeatKernel t y x := by
  have hX := tendsto_perturbEndpoint x
  have hY := tendsto_perturbEndpoint y
  have hF := tendsto_normalizedHeatKernel_endpoints ht hX hY
  have hG := tendsto_normalizedHeatKernel_endpoints ht hY hX
  exact tendsto_nhds_unique hF (hG.congr fun j =>
    normalizedHeatKernel_swap_strict ht (strictMono_perturbEndpoint hy j)
      (strictMono_perturbEndpoint hx j))

set_option maxHeartbeats 800000 in
/-- The bridge observed at time `s` has the same law as the reversed
endpoint bridge observed at time `t`. This includes coincident endpoints. -/
theorem dysonBridgeMarginalMeasure_swap {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (X Y : closedChamber n) :
    dysonBridgeMarginalMeasure s t X Y = dysonBridgeMarginalMeasure t s Y X := by
  unfold dysonBridgeMarginalMeasure
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet] with z hz
  have hZ := (show StrictMono z from hz).monotone
  congr 1
  change normalizedHeatKernel s X.val z * normalizedHeatKernel t z Y.val *
      (Matrix.vandermonde z).det^2 / normalizedHeatKernel (s+t) X.val Y.val =
    normalizedHeatKernel t Y.val z * normalizedHeatKernel s z X.val *
      (Matrix.vandermonde z).det^2 / normalizedHeatKernel (t+s) Y.val X.val
  rw [normalizedHeatKernel_swap hs X.property hZ,normalizedHeatKernel_swap ht hZ Y.property,
    normalizedHeatKernel_swap (add_pos hs ht) X.property Y.property,add_comm s t,
    mul_comm (normalizedHeatKernel s z X.val) (normalizedHeatKernel t Y.val z)]

end
end AggarwalHuang
