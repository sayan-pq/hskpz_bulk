import AggarwalHuang.NoWallBlockModulus
import AggarwalHuang.NoWallGapRates

/-!
# Corollary 4.30 from the small-support Dyson gap estimate
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 800000 in
theorem hasSharpenedNoWallGapEstimates_of_smallSupportDyson
    (hD : HasSmallSupportDysonGapBounds) : HasSharpenedNoWallGapEstimates := by
  obtain ⟨C₀,hC₀,C,hC,hMod⟩ := exists_noWallBlock_middleModulus_bound
  have hFixed := hasLongBridgeFixedTimeGapBounds_of_smallSupportDyson hD
  intro A hA B hB
  obtain ⟨c,hc,C₁,hC₁,C₂,hC₂,hFixed⟩ := hFixed A hA B hB
  obtain ⟨K,hK,hMod⟩ := hMod A hA B hB C₁ hC₁
  obtain ⟨c',hc',hRates⟩ := eventually_bridgeGapMesh_tail hc hC₀ hC
  refine ⟨c',hc',C₁,hC₁,C₂,hC₂,?_⟩
  have hNext := tendsto_add_atTop_nat 1
  filter_upwards [hNext.eventually hFixed,hMod,hNext.eventually hRates,
    hNext.eventually (eventually_bridgeGapMesh_error K hK.le)] with m hFixed hMod hRates hSlack
  intro T hT a b hLen L hOrder hX _
  let n := m+1
  let N := n^15
  let η := Real.log (n:ℝ)^24
  let M := K*(n:ℝ)^3
  let e := (n:ℝ)*(2*C₀*Real.exp (-(n:ℝ)/5)+C*Real.exp (5*(n:ℝ)-(n:ℝ)^2/16))
  let p := c⁻¹*Real.exp (-c*Real.log (n:ℝ)^2)
  have hab : a < b := sub_pos.mp (by
    rw [hLen]
    exact mul_pos ((zero_lt_one.trans hC₁).trans_le hT.1) (onScaleTime_pos (Nat.succ_pos m)))
  have hN : 0 < N := pow_pos (Nat.succ_pos m) _
  have hMod' : noWallBlockMeasure a b m L (blockMiddleModulusFailure m (n/2) M) ≤
      ENNReal.ofReal e := hMod T hT a b hLen L hOrder hX
  have hPoints (i : Fin (N+1)) :
      noWallBlockMeasure a b m L
        (blockFixedTimeGapFailure m (n/2) (middleUnitTime (SixVertexJams.Dyson.heatMeshTime N i)) C₂ η) ≤
          ENNReal.ofReal p := noWallBlockMeasure_fixedTime_gap_le hab L hOrder hLen hX hT hFixed
      (middleUnitTime_mem _)
  have hSlack' (i : Fin (m+1)) :
      2*M*(1/(2*(N:ℝ)))^(1/3:ℝ) ≤ η*onScaleInverseRank i := hSlack i i.isLt
  have h := blockGapEvent_failure_le_of_middleMesh hN hab (noWallBlockMeasure a b m L)
    (show 0 ≤ M by dsimp only [M]; positivity) hMod' hPoints hSlack'
  have he : η+η = 2*Real.log ((m+1:ℕ):ℝ)^24 := by dsimp only [η,n]; ring
  rw [he] at h
  apply h.trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg (N+1)),
    ← ENNReal.ofReal_add (by dsimp only [e]; positivity) (by dsimp only [p]; positivity)]
  exact ENNReal.ofReal_le_ofReal hRates

end

end AggarwalHuang
