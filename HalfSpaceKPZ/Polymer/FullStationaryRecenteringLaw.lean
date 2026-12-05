module

public import HalfSpaceKPZ.Polymer.FullStationarySuperposition
public import HalfSpaceKPZ.Polymer.StationarySHE

/-! # The exact law of the recentered stationary Robin superposition -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def stationaryPathIntegral {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (u y : ℝ)
    (z : C(ℝ,ℝ) × (NoiseTests → ℝ)) : ℝ :=
  ∫ x : ℝ, exp (z.1 x+α*x)*stationaryShiftedRobinKernel ht R u x y z.2

private theorem measurable_stationaryPathIntegral {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (u y : ℝ) :
    Measurable (stationaryPathIntegral ht R u y) := by
  let Ω := C(ℝ,ℝ) × (NoiseTests → ℝ)
  have hP : Measurable (fun q : Ω × ℝ => q.1.1 q.2) :=
    continuous_eval.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hK : Measurable (fun q : Ω × ℝ => stationaryShiftedRobinKernel ht R u q.2 y q.1.2) :=
    (measurable_stationaryShiftedRobinKernel ht R mR u y).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hG := (hP.add (measurable_const.mul measurable_snd : Measurable (fun q : Ω × ℝ => α*q.2))).exp.mul hK
  exact hG.stronglyMeasurable.integral_prod_right'.measurable

private theorem stationaryPathIntegral_eq_setIntegral {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (u y : ℝ) (hy : 0 ≤ u+y)
    (z : C(ℝ,ℝ) × (NoiseTests → ℝ)) :
    stationaryPathIntegral ht R u y z = ∫ x in Ioi (-u),
      exp (z.1 x+α*x)*R.kernel
        ⟨((max 0 (u+x),0),(u+y,t)),le_max_left _ _,hy,ht⟩ (stationaryShiftedNoise u z.2) := by
  rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  unfold stationaryPathIntegral
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 0 ≤ u+x
  · have hx' : x ∈ Ici (-u) := by change -u ≤ x; linarith
    simp [stationaryShiftedRobinKernel,hx,hy,hx']
  · have hx' : x ∉ Ici (-u) := by intro h; apply hx; change -u ≤ x at h; linarith
    simp [stationaryShiftedRobinKernel,hx,hy,hx']

private theorem stationaryPathIntegral_recentered_eq {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (u : ℝ≥0) (y : ℝ)
    (hy : 0 ≤ (u:ℝ)+y) (p : C(ℝ≥0,ℝ)) (ω : NoiseTests → ℝ) :
    stationaryPathIntegral ht R u y
      (twoSidedBrownianPath (shiftedBrownianPath u p,backwardRecenteringPath u p),ω) =
      exp (-(p u+α*(u:ℝ)))*
        stationarySHEPartition ht R ((u:ℝ)+y).toNNReal (p,stationaryShiftedNoise u ω) := by
  rw [stationaryPathIntegral_eq_setIntegral ht R u y hy]
  let k (x : ℝ) := stationaryContinuumIntegrand ht R x.toNNReal ((u:ℝ)+y).toNNReal
    (p,stationaryShiftedNoise u ω)
  have hpre : (fun x : ℝ => x+u) ⁻¹' Ioi (0:ℝ) = Ioi (-(u:ℝ)) := by
    ext x
    simp only [mem_preimage,mem_Ioi]
    constructor <;> intro h <;> linarith
  have he : MeasurableEmbedding (fun x : ℝ => x+u) :=
    (Homeomorph.addRight (u:ℝ)).isClosedEmbedding.measurableEmbedding
  have hShift := ((measurePreserving_add_right (volume : Measure ℝ) (u:ℝ)).setIntegral_preimage_emb
    he k (Ioi 0)).symm
  rw [hpre] at hShift
  change _ = exp (-(p u+α*(u:ℝ)))*(∫ x in Ioi 0, k x)
  rw [hShift,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hz₀ : 0 ≤ (u:ℝ)+z := by change -(u:ℝ) < z at hz; linarith
  have hzp : (u:ℝ)+z = z+(u:ℝ) := add_comm _ _
  unfold k
  rw [twoSidedBrownianPath_interior_branches_apply u p (show -(u:ℝ) ≤ z from hz.le)]
  unfold stationaryContinuumIntegrand brownianInitialWeight stationaryRobinSHEKernel
  simp only [← hzp,Real.coe_toNNReal _ hz₀,Real.coe_toNNReal _ hy,max_eq_right hz₀]
  rw [← mul_assoc,← exp_add]
  congr 1
  congr 1
  ring

private theorem stationaryPathIntegral_stopped_eq {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) (u : ℝ≥0) (y : ℝ)
    (hy : 0 ≤ (u:ℝ)+y) (p : BrownianPathPair) (ω : NoiseTests → ℝ) :
    stationaryPathIntegral ht R u y (twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p),ω) =
      shiftedStationarySHEPartition ht R u y (p,ω) := by
  rw [stationaryPathIntegral_eq_setIntegral ht R u y hy]
  change _ = stationaryPathIntegral ht R u y (twoSidedBrownianPath p,ω)
  rw [stationaryPathIntegral_eq_setIntegral ht R u y hy]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [twoSidedBrownianPath_stopped_apply u p (show -(u:ℝ) ≤ x from hx.le)]

/-- The two-sided Brownian source integral in the shifted half-line has the same
joint law as the stationary Robin masses divided by the initial weight at the
observation origin. All endpoints are driven by a common translated noise. -/
theorem map_shiftedStationarySHEPartition_eq_recentered_robin
    {I : Type*} {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (u : ℝ≥0) (y : I → ℝ)
    (hy : ∀ i, 0 ≤ (u:ℝ)+y i) :
    (brownianPathPairLaw.prod whiteNoiseLaw).map (fun z i => shiftedStationarySHEPartition ht R u (y i) z) =
      (brownianPathLaw.prod whiteNoiseLaw).map (fun z i =>
        exp (-(z.1 u+α*(u:ℝ)))*stationarySHEPartition ht R ((u:ℝ)+y i).toNNReal z) := by
  let V (z : C(ℝ,ℝ) × (NoiseTests → ℝ)) i := stationaryPathIntegral ht R u (y i) z
  have mV : Measurable V := Measurable.of_eval fun i => measurable_stationaryPathIntegral ht R mR u (y i)
  let A (p : C(ℝ≥0,ℝ)) := twoSidedBrownianPath (shiftedBrownianPath u p,backwardRecenteringPath u p)
  let B (p : BrownianPathPair) := twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p)
  have mA : Measurable A := measurable_twoSidedBrownianPath.comp
    ((measurable_shiftedBrownianPath u).prodMk (measurable_backwardRecenteringPath u))
  have mB : Measurable B := measurable_twoSidedBrownianPath.comp
    (measurable_id.prodMap (measurable_stoppedBrownianPath u))
  have hMap : (brownianPathLaw.prod whiteNoiseLaw).map (Prod.map A id) =
      (brownianPathPairLaw.prod whiteNoiseLaw).map (Prod.map B id) := by
    rw [← Measure.map_prod_map _ _ mA measurable_id,← Measure.map_prod_map _ _ mB measurable_id,
      map_BrownianPath_interior_recentered u]
  have hLaw := congrArg (Measure.map V) hMap
  rw [Measure.map_map mV (mA.prodMap measurable_id),Measure.map_map mV (mB.prodMap measurable_id)] at hLaw
  let F (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) i :=
    exp (-(z.1 u+α*(u:ℝ)))*stationarySHEPartition ht R ((u:ℝ)+y i).toNNReal z
  have mF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact (((ContinuousMap.measurable_eval u).comp measurable_fst).add_const _).neg.exp.mul
      ((measurable_stationarySHEPartition ht R mR).comp (measurable_const.prodMk measurable_id))
  have hA : V ∘ Prod.map A id = F ∘ Prod.map id (stationaryShiftedNoise u) := by
    funext z i
    exact stationaryPathIntegral_recentered_eq ht R u (y i) (hy i) z.1 z.2
  have hB : V ∘ Prod.map B id = fun z i => shiftedStationarySHEPartition ht R u (y i) z := by
    funext z i
    exact stationaryPathIntegral_stopped_eq ht R u (y i) (hy i) z.1 z.2
  rw [hA,hB,← Measure.map_map mF (measurable_id.prodMap (measurePreserving_stationaryShiftedNoise u).measurable),
    ← Measure.map_prod_map _ _ measurable_id (measurePreserving_stationaryShiftedNoise u).measurable,
    Measure.map_id,(measurePreserving_stationaryShiftedNoise u).map_eq] at hLaw
  exact hLaw.symm

end HalfSpaceKPZ.Polymer
