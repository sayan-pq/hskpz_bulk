module

public import HalfSpaceKPZ.Polymer.RankThreeDysonCylinderTest
public import HalfSpaceKPZ.Polymer.TropicalRankThreeParticlePathTests

/-! # Brownian tropical rank-three finite-start marked Dyson law -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped Classical NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The actual Brownian tropical sweep with uniform continuous initial
hidden fiber at a fixed strictly ordered visible row. -/
@[expose] def tropicalRankThreeBrownianFiberPathLaw (y : Fin 3 → ℝ) (hy : StrictMono y) :
    ProbabilityMeasure C(ℝ,TropicalRankThreeCoordinates) :=
  ((((rankThreeContinuumHiddenLaw (hy (by decide : (1:Fin 3)<2))
      (hy (by decide : (0:Fin 3)<1))).map (tropicalRankThreeCoordinatesFromHidden (fun i ↦ y i.rev))).prod
        (brownianRankedDriverLaw 2)).map tropicalRankThreePackedPath)

private theorem integral_rankThreeDysonFloorPathTest {N m : ℕ} (hN : 0<N)
    (a : OYParticleConfiguration 3)
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hGrid : grid.Pairwise (fun a b ↦ a.1<b.1)) (hs : ∀ p ∈ grid, 0<p.1)
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1)
    (hm : ∀ i, poissonDriverVertex N (rankThreeGridTimes grid 0 i) ≤ m) :
    let t (i : Fin (grid.length+1)) := (rankThreeGridTimes grid 0 i:ℝ)
    let sample (f : C(ℝ,TropicalRankThreeCoordinates)) (i : Fin (grid.length+1)) :=
      rankThreePathMarkedCoordinates (f (rankThreeFloorEdge N (t i))) + rankThreePathMarkedCoordinates_correction N (t i)
    (∫ b, rankThreeMarkedGridTest F grid hF hG b
      ∂((tropicalRankThreeParticlePathLaw N m a).map sample : Measure _)) =
      rankThreePoissonGridFiberTest N F grid 0 a := by
  intro t sample
  let Q := rankThreeMarkedGridTest F grid hF hG
  have mSample : Measurable sample := Measurable.of_eval fun i ↦
    (continuous_rankThreePathMarkedCoordinates.measurable.comp (ContinuousMap.measurable_eval _)).add measurable_const
  change (∫ b, Q b ∂((tropicalRankThreeParticlePathLaw N m a).map sample : Measure _)) = _
  rw [ProbabilityMeasure.toMeasure_map,integral_map mSample.aemeasurable Q.continuous.aestronglyMeasurable]
  change (∫ f, Q (tropicalRankThreeMarkedGridReadout N t f) ∂(tropicalRankThreeParticlePathLaw N m a : Measure _)) = _
  rw [integral_tropicalRankThreeParticlePathLaw_markedGrid hN a t hm Q,
    ← rankThreeFiberMean_poissonGridWordTest hN F hF grid hG]
  apply congrArg (rankThreeFiberMean a)
  funext q
  rw [← integral_rankThreeChronologicalGridValue N F hF q grid hGrid hs hG]
  apply integral_congr_ae
  exact ae_of_all _ fun ω ↦ by
    change Q (tropicalRankThreeMarkedGridArray N t q ω) = rankThreeChronologicalGridValue N F q ω grid 0
    rw [rankThreeChronologicalGridValue_eq_markedGridTest N F hF q ω grid hG 0]
    refine congrArg Q ?_
    funext i
    have hMesh : rankThreeMesh N = (√(N:ℝ))⁻¹ := by
      rw [rankThreeMesh,max_eq_left (Nat.one_le_iff_ne_zero.mpr hN.ne')]
    unfold t tropicalRankThreeMarkedGridArray rankThreeCenteredParticleReadout
    simp only [hMesh,poissonDriverVertex,div_eq_mul_inv,neg_mul]

/-- The actual Brownian tropical sweep observed at finitely many strictly
increasing positive times has the Dyson backward test law and the uniform
conditional hidden fiber at the final observed upper row. -/
theorem integral_tropicalRankThreeBrownianFiberPathLaw_dysonGrid
    (y : Fin 3 → ℝ) (hy : StrictMono y)
    (a : ℕ → OYParticleConfiguration 3)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N 0 (a N)) atTop (𝓝 y))
    (F : BoundedContinuousFunction RankThreeHidden ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (grid : List (ℝ≥0 × BoundedContinuousFunction (Fin 3 → ℝ) ℝ))
    (hGrid : grid.Pairwise (fun a b ↦ a.1<b.1)) (hs : ∀ p ∈ grid, 0<p.1)
    (hG : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1) :
    (∫ f : C(ℝ,TropicalRankThreeCoordinates), rankThreeMarkedGridTest F grid hF hG
      (fun i ↦ rankThreePathMarkedCoordinates (f (rankThreeGridTimes grid 0 i:ℝ)))
      ∂(tropicalRankThreeBrownianFiberPathLaw y hy : Measure C(ℝ,TropicalRankThreeCoordinates))) =
      rankThreeBrownianGridFiberTest F grid 0 y := by
  let m (N : ℕ) := N*N
  have hm (R : ℕ) : ∀ᶠ N : ℕ in atTop, N*R<m N := by
    filter_upwards [eventually_gt_atTop R] with N hN
    exact Nat.mul_lt_mul_of_pos_left hN (Nat.zero_lt_of_lt hN)
  let t (i : Fin (grid.length+1)) := (rankThreeGridTimes grid 0 i:ℝ)
  have ht (i) : 0≤t i := (rankThreeGridTimes grid 0 i).2
  have hρ := tendsto_tropicalRankThreeParticlePathLaw hm a y hy ha
  have hObs := tendsto_tropicalRankThreePathLaw_markedFloorGrid hρ t ht
  let Q := rankThreeMarkedGridTest F grid hF hG
  have hExpect := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hObs Q
  have hCon := tendsto_rankThreeDysonGridFiberTest F hF grid hGrid hG 0 hs a y hy ha
  have hFloor (i : Fin (grid.length+1)) : ∀ᶠ N in atTop, poissonDriverVertex N (rankThreeGridTimes grid 0 i)≤m N := by
    let R : ℕ := ⌈t i⌉₊
    filter_upwards [hm R] with N hN
    have hR : t i≤(R:ℝ) := Nat.le_ceil _
    have hI : ⌊(N:ℝ)*t i⌋ ≤ (N*R:ℕ) := by
      rw [Int.floor_le_iff]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg N)]
    exact (by simpa only [poissonDriverVertex,Int.toNat_natCast] using Int.toNat_le_toNat hI :
      poissonDriverVertex N (rankThreeGridTimes grid 0 i)≤N*R).trans hN.le
  have hEq : ∀ᶠ N in atTop, 0<N ∧ ∀ i, poissonDriverVertex N (rankThreeGridTimes grid 0 i)≤m N :=
    (eventually_gt_atTop 0).and (eventually_all.mpr hFloor)
  have hExpect' := hExpect.congr' (hEq.mono fun N h ↦
    integral_rankThreeDysonFloorPathTest h.1 (a N) F hF grid hGrid hs hG h.2)
  have hLim := tendsto_nhds_unique hExpect' hCon
  have hM : Measurable (fun (f : C(ℝ,TropicalRankThreeCoordinates)) i ↦ rankThreePathMarkedCoordinates (f (t i))) :=
    Measurable.of_eval fun i ↦ continuous_rankThreePathMarkedCoordinates.measurable.comp (ContinuousMap.measurable_eval _)
  change (∫ b, Q b ∂((tropicalRankThreeBrownianFiberPathLaw y hy).map
    (fun f i ↦ rankThreePathMarkedCoordinates (f (t i))) : Measure _)) = _ at hLim
  rw [ProbabilityMeasure.toMeasure_map,integral_map hM.aemeasurable Q.continuous.aestronglyMeasurable] at hLim
  exact hLim

end HalfSpaceKPZ.Polymer
