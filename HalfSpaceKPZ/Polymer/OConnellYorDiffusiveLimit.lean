module

public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFullChaos
public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveHigherChaos

/-! # The single-layer O'Connell–Yor to full-space SHE limit -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The normalized rescaled Wick partitions converge in (L^2) to the
point-to-point full-space SHE chaos kernel divided by its heat-kernel mean. -/
theorem tendsto_oyRescaledWickPartitionL2
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ oyRescaledWickPartitionL2 N (oyDiffusiveTemperature N)
      (oyDiffusiveRank N y t).toNat (oyDiffusiveCount N 0 x t y) 0 t) atTop
      (𝓝 ((heatKernel t.toNNReal (y-x))⁻¹ •
        sheChaosKernel (a := (x,0)) (b := (y,t)) (fullSHEKernelBound (t-0)) ht)) :=
  tendsto_oyRescaledWickPartitionL2_of_fixedOrders ht x y (tendsto_oyActualDiffusiveOrderTest ht x y)

/-- For arbitrary finite tuples of fixed spacetime endpoints, the normalized
Brownian partitions on the common rescaled noise converge jointly in
probability to the heat-normalized continuous full-space SHE kernels. -/
theorem tendstoInMeasure_oyDiffusiveBrownianPartition_finiteEndpoints {n : ℕ}
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) (t x y : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω i ↦ oyPartition (oyDiffusiveTemperature N)
        (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))) (oyDiffusiveRank N (y i) (t i)).toNat
        (oyDiffusiveCount N 0 (x i) (t i) (y i)) 0 (t i) /
        (Real.exp (t i*(oyDiffusiveTemperature N)^2/2)*
          ((t i)^(oyDiffusiveCount N 0 (x i) (t i) (y i))/((oyDiffusiveCount N 0 (x i) (t i) (y i)).factorial:ℝ)))) atTop
      (fun ω i ↦ F.kernel ⟨((x i,0),(y i,t i)),Set.mem_univ _,Set.mem_univ _,ht i⟩ ω/
        heatKernel (t i).toNNReal (y i-x i)) :=
  tendstoInMeasure_oyDiffusiveBrownianPartition_finiteEndpoints_of_fixedOrders F t x y ht
    (fun i ↦ tendsto_oyActualDiffusiveOrderTest (ht i) (x i) (y i))

/-- At a fixed endpoint the normalized Brownian partition converges in
probability to the corresponding continuous full-space SHE kernel divided
by its heat-kernel mean. -/
theorem tendstoInMeasure_oyDiffusiveBrownianPartition
    (F : ContinuousSHEVersion fullSHEKernelBound Set.univ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    TendstoInMeasure whiteNoiseLaw
      (fun N ω ↦ oyPartition (oyDiffusiveTemperature N)
        (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))) (oyDiffusiveRank N y t).toNat
        (oyDiffusiveCount N 0 x t y) 0 t /
        (Real.exp (t*(oyDiffusiveTemperature N)^2/2)*
          (t^(oyDiffusiveCount N 0 x t y)/((oyDiffusiveCount N 0 x t y).factorial:ℝ)))) atTop
      (fun ω ↦ F.kernel ⟨((x,0),(y,t)),Set.mem_univ _,Set.mem_univ _,ht⟩ ω/heatKernel t.toNNReal (y-x)) :=
  tendstoInMeasure_oyDiffusiveBrownianPartition_of_fixedOrders F ht x y (tendsto_oyActualDiffusiveOrderTest ht x y)

end HalfSpaceKPZ.Polymer
